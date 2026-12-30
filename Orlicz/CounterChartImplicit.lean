import Orlicz.CounterChartProjection
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-! # The translation parameter from the two moment equations -/

noncomputable section

open Set Metric Filter Topology MeasureTheory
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

variable {α : ℝ≥0} {ε : ℝ} {p : ℝ × ℝ} {b : Space 2 α} {w : Ambient 2 → ℝ}

namespace Chart

theorem apply_zero {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F →L[ℝ] G} {g : E → F} {x : E} {D : E →L[ℝ] F}
    (hf : DifferentiableAt ℝ f x) (hg : HasFDerivAt g D x) (hz : g x = 0) :
    HasFDerivAt (fun z => f z (g z)) ((f x).comp D) x := by
  simpa only [hz,map_zero,add_zero] using hf.hasFDerivAt.clm_apply hg

abbrev Data (α : ℝ≥0) := ℝ × Space 2 α

def seed (α : ℝ≥0) (ε : ℝ) (p : ℝ × ℝ) : Data α := (ε,lift α ε p)

def equation (α : ℝ≥0) (z : Data α × ℝ × ℝ) :=
  center α z.1.1 z.2 (lift α z.1.1 z.2 - z.1.2)

theorem equation_self (α : ℝ≥0) (ε : ℝ) (p : ℝ × ℝ) :
    equation α (seed α ε p,p) = 0 := by
  simp [equation,seed]

theorem equation_smooth (α : ℝ≥0) (h : Good ε p) :
    ContDiffAt ℝ ∞ (equation α) (seed α ε p,p) := by
  let r := (seed α ε p,p)
  have hc : ContDiff ℝ ∞ (fun z : Data α × ℝ × ℝ => (z.1.1,z.2)) :=
    contDiff_fst.fst.prodMk contDiff_snd
  exact ((center_smooth α h).comp r hc.contDiffAt).clm_apply
    (((lift_smooth α).comp hc).contDiffAt.sub contDiffAt_fst.snd)

theorem center_at (α : ℝ≥0) (h : Good ε p) : ContDiffAt ℝ ∞ (center α ε) p :=
  (center_smooth α h).comp (f:=fun q => (ε,q)) p (contDiffAt_const.prodMk contDiffAt_id)

theorem equation_deriv (ha : 0 < α) (ha' : α ≤ 1) (h : Good ε p) :
    HasFDerivAt (fun q => equation α (seed α ε p,q)) (ContinuousLinearMap.id ℝ _) p := by
  have hh := apply_zero ((center_at α h).differentiableAt (by simp))
    ((lift_deriv α ε p).sub_const (lift α ε p)) (sub_self _)
  exact hh.congr_fderiv (ContinuousLinearMap.ext (center_dirs ha ha' h))

theorem invertible (ha : 0 < α) (ha' : α ≤ 1) (h : Good ε p) :
    (fderiv ℝ (equation α) (seed α ε p,p) ∘L
      ContinuousLinearMap.inr ℝ (Data α) (ℝ × ℝ)).IsInvertible := by
  have hh := ((equation_smooth α h).differentiableAt (by simp)).hasFDerivAt.comp p
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) (seed α ε p) p)
  exact ⟨ContinuousLinearEquiv.refl ℝ _,(equation_deriv ha ha' h).unique hh⟩

/-- All translates near the reference support use one implicit function. -/
structure Implicit (α : ℝ≥0) (δ : ℝ) where
  param : Data α → ℝ × ℝ
  smooth : ContDiffAt ℝ ∞ param (seed α δ 0)
  at_seed : param (seed α δ 0) = 0
  solves : ∀ᶠ z in 𝓝 (seed α δ 0), equation α (z,param z) = 0
  unique : ∀ᶠ z in 𝓝 (seed α δ 0,(0:ℝ × ℝ)), equation α z = 0 → param z.1 = z.2

theorem implicit_exists (ha : 0 < α) (ha' : α ≤ 1) (hε : Small ε) :
    Nonempty (Implicit α ε) := by
  have hc := equation_smooth α (good_origin hε)
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hh := invertible ha ha' (good_origin hε)
  refine ⟨hc.implicitFunction hn hh,hc.contDiffAt_implicitFunction hn hh,
    hc.implicitFunction_apply_self hn hh,?_,?_⟩
  · simpa only [equation_self] using hc.eventually_apply_implicitFunction hn hh
  · filter_upwards [hc.eventually_apply_eq_iff_implicitFunction hn hh] with z hz h
    exact hz.mp (h.trans (equation_self _ _ _).symm)

end Chart

end Orlicz.Counter.Time
