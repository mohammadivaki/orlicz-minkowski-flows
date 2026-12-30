import Orlicz.CounterTimeProblem

/-! # A common plateau operator for nearby bodies -/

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

open MeasureTheory ParabolicCurvature ParabolicCurvature.Evolution

abbrev Parameter := ℝ × (ℝ × ℝ)

theorem origin_small : Small 0 := by
  refine ⟨le_rfl,by norm_num [R],fun u v => ?_⟩
  have he : Hext 0 = fun _ => 1 := by funext x; simp [Hext]
  rw [he]
  simp [Newton.form]

theorem origin_x : (0 : ℝ) ∈ Icc 0 R := by norm_num [R]

theorem uniform_operator :
    ∃ Q : Point 2 → ℝ, Scalar.Operator (1:Profile 2) (fun _ => 1) Q := by
  have h : Paper.Smooth (1:Profile 2) := fun _ =>
    ⟨fun _ => 1,contDiffAt_const,Eventually.of_forall fun _ => rfl⟩
  exact Scalar.operator_exists (by decide : 0 < 2) h (fun _ => one_pos)
    ⟨contDiffOn_const,fun _ _ => one_pos⟩

def volumeFactor (ε : ℝ) (x : Ambient 2) :=
  Newton.ambientDensity 2 (Hext ε) (Continuation.unit x)

theorem volumeFactor_smooth {x : Ambient 2} (hx : x ≠ 0) (ε : ℝ) :
    ContDiffAt ℝ ∞ volumeFactor.uncurry (ε,x) := by
  have hh : ContDiff ℝ ∞ (Function.uncurry Hext) :=
    contDiff_const.add (contDiff_fst.mul (cubic_smooth.comp contDiff_snd))
  have hs := Newton.smooth_ambientDensity (f := Hext) 2
    (hh.contDiffAt (x := (ε,Continuation.unit x)))
  have hh' : ContDiffAt ℝ ∞ (fun w : ℝ × Ambient 2 => (w.1,Continuation.unit w.2)) (ε,x) :=
    contDiffAt_fst.prodMk ((Continuation.unit_smooth hx).comp (ε,x) (f:=Prod.snd) contDiffAt_snd)
  have he := hs.comp (ε,x) hh'
  exact he

variable {ε x y : ℝ} {Q : Point 2 → ℝ}

theorem volumeFactor_dir (ε : ℝ) (u : Directions 2) :
    volumeFactor ε u.val = g ε u := by
  rw [volumeFactor,Continuation.unit,norm_dir,inv_one,one_smul,Newton.ambientDensity_dir]
  rfl

theorem volumeFactor_pos (hε : Small ε) {x : Ambient 2} (hx : x ≠ 0) :
    0 < volumeFactor ε x := by
  let u : Directions 2 := ⟨_,Continuation.unit_mem hx⟩
  change 0 < Newton.ambientDensity 2 (Hext ε) u.val
  rw [Newton.ambientDensity_dir]
  exact g_pos hε u

attribute [local irreducible] volumeFactor

def jointlyPositive : Set (ℝ × Point 2) :=
  {z | z.2 ∈ rootDomain 2 ∧ 0 < volumeFactor z.1 z.2.1.1}

theorem jointlyPositive_open : IsOpen jointlyPositive := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  have hc : ContinuousAt (fun w : ℝ × Point 2 => volumeFactor w.1 w.2.1.1) z :=
    (volumeFactor_smooth hz.1.1 z.1).continuousAt.comp (f:=fun w : ℝ × Point 2 => (w.1,w.2.1.1))
      (continuousAt_fst.prodMk continuousAt_snd.fst.fst)
  have hh : ∀ᶠ w : ℝ × Point 2 in 𝓝 z, w.2 ∈ rootDomain 2 :=
    continuous_snd.continuousAt.eventually ((rootDomain_open 2).mem_nhds hz.1)
  have he : ∀ᶠ w : ℝ × Point 2 in 𝓝 z, 0 < volumeFactor w.1 w.2.1.1 :=
    hc.eventually (lt_mem_nhds hz.2)
  exact hh.and he

def family (Q : Point 2 → ℝ) (ε : ℝ) (z : Point 2) :=
  (Q z + z.1.2.1) / volumeFactor ε z.1.1 - z.1.2.1

theorem family_smooth (hQ : Scalar.Operator (1 : Profile 2) (fun _ => 1) Q) :
    ContDiffOn ℝ ∞ (family Q).uncurry jointlyPositive := by
  intro z hz
  have hv : ContDiffAt ℝ ∞ (fun w : ℝ × Point 2 => volumeFactor w.1 w.2.1.1) z :=
    (volumeFactor_smooth hz.1.1 z.1).comp z (f:=fun w : ℝ × Point 2 => (w.1,w.2.1.1)) (contDiffAt_fst.prodMk contDiffAt_snd.fst.fst)
  have hc := (hQ.smooth.contDiffAt ((rootDomain_open 2).mem_nhds hz.1)).comp z (f:=Prod.snd) contDiffAt_snd
  exact (((hc.add contDiffAt_snd.fst.snd.fst).div hv hz.2.ne').sub
    contDiffAt_snd.fst.snd.fst).contDiffWithinAt

theorem family_operator (hQ : Scalar.Operator (1 : Profile 2) (fun _ => 1) Q)
    (hε : Small ε) : Scalar.Operator (f ε) (fun _ => 1) (family Q ε) := by
  have hv (z : Point 2) (hz : z ∈ rootDomain 2) : (ε,z) ∈ jointlyPositive :=
    ⟨hz,volumeFactor_pos hε hz.1⟩
  have hs (z) (hz : z ∈ rootDomain 2) : ContDiffAt ℝ ∞ (family Q ε) z := by
    have hc := (family_smooth hQ).contDiffAt (jointlyPositive_open.mem_nhds (hv z hz))
    exact hc.comp z (f:=fun w => (ε,w)) (contDiffAt_const.prodMk contDiffAt_id)
  refine ⟨fun z hz => (hs z hz).contDiffWithinAt,?_,?_⟩
  · intro z hz v h
    let V : Point 2 := ((0,0,(innerSL ℝ v.val).smulRight v.val),0)
    have h₀ : 0 < fderiv ℝ Q z V := hQ.elliptic z hz v h
    have h₁ := ((hQ.smooth.contDiffAt ((rootDomain_open 2).mem_nhds hz)).differentiableAt
      (by simp)).hasFDerivAt
    have h₂ : HasDerivAt (fun t : ℝ => Q (z+t • V)) (fderiv ℝ Q z V) 0 :=
      h₁.hasLineDerivAt V
    have h₃ : HasDerivAt (fun t : ℝ => family Q ε (z+t • V))
        (fderiv ℝ (family Q ε) z V) 0 :=
      ((hs z hz).differentiableAt (by simp)).hasFDerivAt.hasLineDerivAt V
    have h₄ := (((h₂.add_const z.1.2.1).div_const (volumeFactor ε z.1.1)).sub_const z.1.2.1)
    have h₅ : ∀ t : ℝ, family Q ε (z + t • V) =
        (Q (z+t • V) + z.1.2.1) / volumeFactor ε z.1.1 - z.1.2.1 := by
      intro t
      have ha : (z + t • V).1.1 = z.1.1 := by
        change z.1.1 + t • (0:Ambient 2) = _
        rw [smul_zero,add_zero]
      have hb : (z + t • V).1.2.1 = z.1.2.1 := by
        change z.1.2.1 + t * (0:ℝ) = _
        rw [mul_zero,add_zero]
      rw [family,ha,hb]
    change 0 < fderiv ℝ (family Q ε) z V
    rw [h₃.unique (h₄.congr_of_eventuallyEq (Eventually.of_forall h₅))]
    exact div_pos h₀ (volumeFactor_pos hε (x:=z.1.1) hz.1)
  · intro z hz r hr hu
    let u : Directions 2 := ⟨z.1.1,by simpa [Metric.mem_sphere] using hu⟩
    rw [family,hQ.value _ hz r hr hu]
    change (Paper.radial (1:Profile 2) u.val * _ * _ * _ - _ + _) / volumeFactor ε u.val - _ =
      Paper.radial (f ε) u.val * _ * _ * _ - _
    rw [Paper.radial_val,Paper.radial_val,f_apply hε,volumeFactor_dir]
    simp only [one_apply]
    ring

end Orlicz.Counter.Time
