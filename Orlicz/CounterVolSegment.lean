import Orlicz.CounterChartOutput
import Orlicz.CounterTimeResidual
import Orlicz.CounterTimeContinuity
import Orlicz.CounterVolReflectionFlow
import Orlicz.CounterUnit

/-! # The classical segment defined by the nonlinear solution -/

noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff NNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical ChristoffelMinkowski.Short
open TauCeti TauCeti.ParabolicSpaceTime
open ParabolicCurvature ParabolicCurvature.Analysis ParabolicCurvature.Evolution

namespace Orlicz.Counter

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000

attribute [local instance] derivativesGroup derivativesSpace bilinearGroup bilinearSpace
  dualGroup dualSpace derivativesFinite

namespace Time


variable {α : ℝ≥0} {T : ℝ}

section

variable {n : ℕ} {W : Solver n α T} {B : Rates n α T} {D : Ambient n → Rate n}

/-- Version of `recover` with C² initial data. -/
theorem recoverC2 {P : Jets n α T → Round n α T}
    {G : Point n → ℝ} {s d : Ambient n → ℝ} {q z b : Jets n α T}
    (hs : Newton.Smooth s) (hd : ∀ x : Directions n, ContDiffAt ℝ 2 d x.val)
    (hz : ∀ p, z p = data s p.val.space.val)
    (hq : ∀ p, q p = delta d p.val.space.val)
    (hP : ∀ p, P (z+b) p = G ((z+b) p))
    (hW : LinearSolves D W) (hB : Acts D B)
    (hb : b = q + W (P (z+b) - B (b-q))) :
    ∃ u : ℝ → Ambient n → ℝ,
      (∀ a, u 0 a = s a + d a) ∧
      (∀ t, ∀ x : Directions n, ContDiffAt ℝ 2 (u t) x.val) ∧
      ∀ x : Directions n, ∀ t : Icc (0:ℝ) T,
        (z+b) (slabMk x t) = data (u t) x.val ∧
        HasDerivWithinAt (fun r => u r x.val) (G (data (u t) x.val)) (Icc 0 T) t := by
  let f := P (z+b) - B (b-q)
  obtain ⟨v,h0,hv,hv'⟩ := hW.solve f
  let u := fun t a => s a + (d a + v t a)
  have hs' (x : Directions n) : ContDiffAt ℝ 2 s x.val := (hs x).of_le (by simp)
  have hd' (x : Directions n) : ContDiffAt ℝ 2 d x.val := hd x
  refine ⟨u,fun a => by simp [u,h0],
    fun t x => (hs' x).add ((hd' x).add (hv t).contDiffAt),?_⟩
  intro x t
  have he : (z+b) (slabMk x t) = data (u t) x.val := by
    have ha := data_add (hs' x) ((hd' x).add (hv t).contDiffAt)
    rw [HolderSpace.add_apply, hz,hb,HolderSpace.add_apply,hq,space_slabMk]
    rw [ha,delta_add (hd' x) (hv t).contDiffAt]
    exact congrArg (fun h => data s x.val + (delta d x.val + h)) (hv' x t).1
  refine ⟨he,?_⟩
  have hh : b-q = W f := sub_eq_iff_eq_add'.mpr hb
  apply (((hv' x t).2.const_add (d x.val)).const_add (s x.val)).congr_deriv
  unfold f at *
  rw [HolderSpace.sub_apply,hB,space_slabMk,hh,(hv' x t).1,hP,he]
  ring

end

variable {ε : ℝ} {F : ℝ → Pair} {s : State α} {A : Plan α T} {C : Chart.Implicit α 0}
    {K r E : ℝ} {P : Jets 2 α T → Round 2 α T} {b : Jets 2 α T}

theorem symmetric_start (hα : 0 < α) (hα₁ : α < 1) (hs : admissible ε s.1 s.2.2) :
    Symmetric (Time.support ε s) := by
  intro u
  simp only [Time.support,map_add,map_smul,Chart.value_lift hα hα₁.le,_root_.add_apply,
    _root_.smul_apply,Hp_symmetric ε s.1.1 s.1.2 u,hs.2.1 u]

theorem segment (hα : 0 < α) (hα₁ : α < 1) (hT : 0 < T) (hε : Small ε)
    (hF : Perturbation F) (hs : admissible ε s.1 s.2.2) (hC : C.Bounds ε s.1 K r)
    (hB : Acts (rate (A.G ε) (base ε s.1)) (A.B (ε,s.1)))
    (hW : LinearSolves (rate (A.G ε) (base ε s.1)) (A.W (ε,s.1)))
    (hb : Solved P (A.Z (ε,s.1)) (A.B (ε,s.1)) (A.W (ε,s.1))
      (Static (s.2.1 • Chart.lift α ε s.1 + s.2.2)) K E b)
    (hi : ∀ q, (A.Z (ε,s.1)+b) q ∈ rootDomain 2 ∧
      P (A.Z (ε,s.1)+b) q = actual (A.G ε) (Counter.speed F) ((A.Z (ε,s.1)+b) q))
    (hr : radius K * E ≤ r) :
    let out := C.chart ε s.1 (trace (Spectrum.t₁ hT) b)
    admissible ε out.1 out.2.2 ∧ Segment α (actual (A.G ε) (Counter.speed F)) T
      (Time.support ε s) (Time.support ε out) ε s.1 (radius K * E) := by
  obtain ⟨w,hw⟩ := hs.1
  let d := fun x => s.2.1 * base ε s.1 x + w x
  have hd : Represents (s.2.1 • Chart.lift α ε s.1 + s.2.2) d :=
    ((Chart.lift_rep hα hα₁.le ε s.1).smul s.2.1).add hw
  obtain ⟨u,h₀,hu,he⟩ := recoverC2 (base_smooth ε s.1) hd.1 (A.value (ε,s.1))
    (fun p => hd.2 p.val.space) (fun q => (hi q).2) hW hB hb.fixed
  have hu₀ (x : Directions 2) : u 0 x.val = Time.support ε s x := by
    rw [h₀,Time.support,_root_.add_apply,Chart.value_rep hd]
    rfl
  have hz : Symmetric (fun x => u 0 x.val) := by
    simp_rw [hu₀]
    exact symmetric_start hα hα₁ hs
  have hh : Symmetric (fun x => u T x.val) := hz.flow (u:=u) hε
    (actual_operator (A.operator hε) (speed_smooth hF)) _ (fun q => (hi q).1)
    (fun t => hu t) he (Spectrum.t₁ hT)
  have ht (t : Icc (0:ℝ) T) : Represents (trace t b) (fun v => u t v - base ε s.1 v) := by
    refine ⟨fun x => (hu t x).sub ((base_smooth ε s.1 x).of_le (by simp)),fun x => ?_⟩
    have H := (he x t).1
    rw [HolderSpace.add_apply,A.value,space_slabMk,data_eq,data_eq,add_assoc] at H
    rw [delta_sub (hu t x) ((base_smooth ε s.1 x).of_le (by simp))]
    exact eq_sub_iff_add_eq'.mpr (add_left_cancel H)
  have hs' (t : Icc (0:ℝ) T) (x : Directions 2) :
      Hp ε s.1.1 s.1.2 x + (u t x.val - base ε s.1 x.val) = u t x.val := add_sub_cancel _ _
  have hn (t : Icc (0:ℝ) T) : ‖trace t b‖ ≤ radius K * E :=
    ((trace t).le_of_opNorm_le (norm_trace t) b).trans ((one_mul _).le.trans hb.size)
  obtain ⟨ho,ho'⟩ := hC.valid_output hα hα₁ hε ((hn (Spectrum.t₁ hT)).trans hr)
    (ht _) (by simp_rw [hs']; exact hh)
  refine ⟨ho,A.Z (ε,s.1)+b,u,hu₀,fun x => ?_,fun t x => ?_,fun q => (hi q).1,
    fun t => hu t,he⟩
  · exact ((ho' x).trans (hs' _ x)).symm
  · rw [← Real.norm_eq_abs]
    change ‖u t x.val - base ε s.1 x.val‖ ≤ _
    rw [← Chart.value_rep (ht t)]
    have hh := height.le_of_opNorm_le norm_height (trace t b x)
    rw [one_mul] at hh
    exact hh.trans (((trace t b).norm_apply_le x).trans (hn t))

end Time

end Orlicz.Counter
