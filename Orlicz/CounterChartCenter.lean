import Orlicz.CounterChartPairing

/-! # The translation coefficients and the inverse Gram matrix -/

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

theorem smooth_prod {E F G X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {f : X → E →L[ℝ] F} {g : X → E →L[ℝ] G}
    {x : X} (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    ContDiffAt ℝ ∞ (fun z => (f z).prod (g z)) x := by
  let L : (E →L[ℝ] F) × (E →L[ℝ] G) ≃ₗᵢ[ℝ] E →L[ℝ] F × G :=
    ContinuousLinearMap.prodₗᵢ ℝ
  exact L.toContinuousLinearEquiv.contDiff.contDiffAt.comp x (hf.prodMk hg)

def entry (α : ℝ≥0) (ε : ℝ) (p : ℝ × ℝ) (i : Fin 2) : Space 2 α →L[ℝ] ℝ :=
  (Gram ε p)⁻¹ i 0 • moment α ε p 0 + (Gram ε p)⁻¹ i 1 • moment α ε p 1

def center (α : ℝ≥0) (ε : ℝ) (p : ℝ × ℝ) : Space 2 α →L[ℝ] ℝ × ℝ :=
  (entry α ε p 0).prod (entry α ε p 1)

theorem entry_smooth (α : ℝ≥0) (h : Good ε p) (i : Fin 2) :
    ContDiffAt ℝ ∞ (fun z : ℝ × ℝ × ℝ => entry α z.1 z.2 i) (ε,p) := by
  have ha := Gram_inverse_smooth h.hp h.det i
  have hb := moment_smooth α h.hp
  exact ((ha 0).smul (hb 0)).add ((ha 1).smul (hb 1))

theorem center_smooth (α : ℝ≥0) (h : Good ε p) :
    ContDiffAt ℝ ∞ (fun z : ℝ × ℝ × ℝ => center α z.1 z.2) (ε,p) :=
  smooth_prod (entry_smooth α h 0) (entry_smooth α h 1)

theorem entry_apply (ε : ℝ) (p : ℝ × ℝ) (i : Fin 2) (b : Space 2 α) :
    entry α ε p i b = (Gram ε p)⁻¹ i 0 * moment α ε p 0 b +
      (Gram ε p)⁻¹ i 1 * moment α ε p 1 b := rfl

theorem center_apply (ε : ℝ) (p : ℝ × ℝ) (b : Space 2 α) :
    center α ε p b = (entry α ε p 0 b,entry α ε p 1 b) := rfl

theorem center_vector (ε : ℝ) (p : ℝ × ℝ) (b : Space 2 α) :
    ![(center α ε p b).1,(center α ε p b).2] =
      (Gram ε p)⁻¹.mulVec (fun i => moment α ε p i b) := by
  funext i
  fin_cases i <;> simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two,center_apply,entry_apply]

theorem center_zero_iff (h : Good ε p) (b : Space 2 α) :
    center α ε p b = 0 ↔ ∀ i, moment α ε p i b = 0 := by
  constructor
  · intro hm
    have hh := center_vector ε p b
    rw [hm,show (![((0:ℝ × ℝ).1),((0:ℝ × ℝ).2)] : Pair) = 0 by ext i; fin_cases i <;> rfl] at hh
    have hk := congrArg (Gram ε p).mulVec hh.symm
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h.det),
      Matrix.one_mulVec,Matrix.mulVec_zero] at hk
    exact fun i => congrFun hk i
  · intro hm
    simp [center_apply,entry_apply,hm]

theorem center_lift (ha : 0 < α) (ha' : α ≤ 1) (hε : Small ε) (h : Good ε p) :
    center α ε p (lift α ε p) = 0 :=
  (center_zero_iff h _).mpr (moment_lift ha ha' hε h)

theorem center_dirs (ha : 0 < α) (ha' : α ≤ 1) (h : Good ε p) (q : ℝ × ℝ) :
    center α ε p (dirs α p q) = q := by
  have hh : (fun i => moment α ε p i (dirs α p q)) =
      (Gram ε p).mulVec ![q.1,q.2] := by
    funext i
    simp [dirs_apply,moment_dir ha ha' h,Matrix.mulVec,dotProduct,Fin.sum_univ_two,mul_comm]
  have hk := center_vector ε p (dirs α p q)
  rw [hh,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h.det),
    Matrix.one_mulVec] at hk
  exact Prod.ext (congrFun hk 0) (congrFun hk 1)

end Chart

end Orlicz.Counter.Time
