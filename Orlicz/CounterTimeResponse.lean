import Orlicz.CounterTimeSlab
import Orlicz.CounterTimeStep
import ParabolicCurvature.Analysis.Problem

/-! # Dependence on the coefficients and recovery of the equation -/

noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff NNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical ChristoffelMinkowski.Short
open TauCeti TauCeti.ParabolicSpaceTime
open ParabolicCurvature.Analysis

namespace Orlicz.Counter.Time

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000

attribute [local instance] derivativesGroup derivativesSpace bilinearGroup bilinearSpace
  dualGroup dualSpace derivativesFinite

variable {α : ℝ≥0} {T : ℝ} {n : ℕ}


abbrev Solver (n : ℕ) (α : ℝ≥0) (T : ℝ) :=
  ParabolicCurvature.Analysis.Response n α T
abbrev Rates (n : ℕ) (α : ℝ≥0) (T : ℝ) :=
  Jets n α T →L[ℝ] Round n α T

def Acts (D : Ambient n → Rate n) (B : Rates n α T) :=
  ∀ b p, B b p = D p.val.space.val (b p)

def transfer (W : Solver n α T) (B B' : Rates n α T) : Round n α T →L[ℝ] Round n α T :=
  1 - (B' - B).comp W

def correct (W : Solver n α T) (B B' : Rates n α T) : Solver n α T :=
  W.comp (Ring.inverse (transfer W B B'))

variable {W : Solver n α T} {B B' : Rates n α T} {D D' : Ambient n → Rate n}

theorem correct_solves (hW : LinearSolves D W) (hB : Acts D B) (hB' : Acts D' B')
    (hu : IsUnit (transfer W B B')) :
    LinearSolves D' (correct W B B') := by
  constructor
  intro f
  let g := Ring.inverse (transfer W B B') f
  have he : g - (B' (W g) - B (W g)) = f := by
    change transfer W B B' (Ring.inverse (transfer W B B') f) = _
    exact DFunLike.congr_fun (Ring.mul_inverse_cancel _ hu) f
  obtain ⟨u,h₀,hs,hh⟩ := hW.solve g
  refine ⟨u,h₀,hs,fun x t => ⟨(hh x t).1,?_⟩⟩
  have hm := congrArg (fun h : Round n α T => h (slabMk x t)) he
  rw [HolderSpace.sub_apply,HolderSpace.sub_apply,hB',hB,space_slabMk,(hh x t).1] at hm
  apply (hh x t).2.congr_deriv
  linarith

theorem finite_solver_near {I : Type*} [TopologicalSpace I] {i : I}
    {B : I → Rates n α T} {D : I → Ambient n → Rate n}
    (hT : 0 < T) (hd : SmoothRate (D i)) (he : Elliptic (D i))
    (hα : 0 < α) (hα₁ : α < 1)
    (hc : Continuous B) (hB : ∀ᶠ j in 𝓝 i, Acts (D j) (B j)) :
    ∃ (W : I → Solver n α T) (K : ℝ), 0 < K ∧
      ∀ᶠ j in 𝓝 i, ContinuousAt W j ∧ ‖W j‖ ≤ K ∧ LinearSolves (D j) (W j) := by
  obtain ⟨V,hV⟩ := finite_solver hT hd he hα hα₁
  let A (j : I) := transfer V (B i) (B j)
  let W (j : I) := correct V (B i) (B j)
  have hc' : Continuous A :=
    continuous_const.sub ((hc.sub continuous_const).clm_comp continuous_const)
  have hu : IsUnit (A i) := by simp [A,transfer]
  have hi : ∀ᶠ j in 𝓝 i, IsUnit (A j) := hc'.continuousAt.eventually (Units.isOpen.mem_nhds hu)
  have hs (j : I) (hj : IsUnit (A j)) : ContinuousAt W j := by
    have hh : ContinuousAt Ring.inverse (A j) := NormedRing.inverse_continuousAt hj.unit
    exact continuousAt_const.clm_comp (hh.comp hc'.continuousAt)
  refine ⟨W,‖W i‖+1,by positivity,?_⟩
  filter_upwards [hB,hi,(hs i hu).norm.eventually (gt_mem_nhds (lt_add_one ‖W i‖))]
    with j hB' hj hK
  exact ⟨hs _ hj,le_of_lt hK,correct_solves hV hB.self_of_nhds hB' hj⟩

/-- On every point of the cylinder the displacement has the stated
jet and the solution satisfies the fully nonlinear equation. -/
theorem recover {P : Jets n α T → Round n α T}
    {G : Point n → ℝ} {s d : Ambient n → ℝ} {q z b : Jets n α T}
    (hs : Newton.Smooth s) (hd : Newton.Smooth d)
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
  have hd' (x : Directions n) : ContDiffAt ℝ 2 d x.val := (hd x).of_le (by simp)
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

end Orlicz.Counter.Time
