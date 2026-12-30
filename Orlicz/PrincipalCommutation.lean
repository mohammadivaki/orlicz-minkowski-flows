import Orlicz.PrincipalParallel

/-! # Commutation of the two second derivatives of the support Hessian

This is the calculation of GuanMaCommutator in ChristoffelMinkowski,
applied to the unsorted principal frame selected for the path.
-/

noncomputable section

open Set Filter Topology MeasureTheory ConvexBody
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace Orlicz

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 850000

variable {n : ℕ}

open Homotopy

open Newton Real
namespace PrincipalCommutation

section Symmetry
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E}

private theorem third_swap (h : ContDiffAt ℝ 3 f x) (a b c : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x a b c =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x a c b := by
  have he : (fun y => fderiv ℝ (fderiv ℝ f) y b c) =ᶠ[𝓝 x]
      fun y => fderiv ℝ (fderiv ℝ f) y c b := by
    filter_upwards [h.eventually (by simp)] with y hy
    exact hy.isSymmSndFDerivAt (by norm_num) _ _
  have hd := ((h.fderiv_right (m := 2) (by norm_num)).fderiv_right
    (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hi (v w : E) := ((hd.hasFDerivAt.clm_apply (hasFDerivAt_const v x)).clm_apply
    (hasFDerivAt_const w x)).fderiv
  have hh := he.fderiv_eq (𝕜 := ℝ)
  rw [hi, hi] at hh
  simpa using DFunLike.congr_fun hh a

private theorem fourth_swap (h : ContDiffAt ℝ ∞ f x) (a b c d : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ f))) x a b c d =
      fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ f))) x a b d c := by
  have he : (fun y => fderiv ℝ (fderiv ℝ (fderiv ℝ f)) y b c d) =ᶠ[𝓝 x]
      fun y => fderiv ℝ (fderiv ℝ (fderiv ℝ f)) y b d c := by
    filter_upwards [(h.of_le (show 3 ≤ (∞ : WithTop ℕ∞) by simp)).eventually
      (by simp)] with y hy
    exact third_swap hy _ _ _
  have hd := (((h.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)).fderiv_right
    (m := ∞) (by simp)).differentiableAt (by simp)
  have hi (v w : E) := (((hd.hasFDerivAt.clm_apply (hasFDerivAt_const b x)).clm_apply
    (hasFDerivAt_const v x)).clm_apply (hasFDerivAt_const w x)).fderiv
  have hh := he.fderiv_eq (𝕜 := ℝ)
  rw [hi, hi] at hh
  simpa using DFunLike.congr_fun hh a

private theorem fourth_pairs (h : ContDiffAt ℝ ∞ f x) (a b : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ f))) x a a b b =
      fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ f))) x b b a a := by
  have hd := h.fderiv_right (m := 3) (by simp)
  have he := hd.fderiv_right (m := 2) (by norm_num)
  rw [third_swap hd a a b, he.isSymmSndFDerivAt (by simp) a b,
    fourth_swap h b a a b, third_swap hd b a b]

end Symmetry

def twice (g : ℝ → ℝ) : ℝ := deriv (deriv g) 0

private theorem circle_second {f : Ambient n → ℝ} {x a b : Ambient n}
    (h : ContDiffAt ℝ ∞ f x) (ha : ⟪a,a⟫ = 1) :
    twice (fun t => form f (cos t • x + sin t • b) a a) =
      fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ f))) x b b a a -
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x x a a -
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x b b x +
      fderiv ℝ (fderiv ℝ f) x x x - fderiv ℝ (fderiv ℝ f) x b b := by
  let c (t : ℝ) := cos t • x + sin t • b
  let v (t : ℝ) := -sin t • x + cos t • b
  have hc : c 0 = x := by simp [c]
  have hv : v 0 = b := by simp [v]
  have dc (t) : HasDerivAt c (v t) t :=
    ((Real.hasDerivAt_cos t).smul_const x).add ((Real.hasDerivAt_sin t).smul_const b)
  have dv : HasDerivAt v (-x) 0 := by
    simpa [v] using! (((Real.hasDerivAt_sin 0).neg.smul_const x).add
      ((Real.hasDerivAt_cos 0).smul_const b))
  have hd := h.fderiv_right (m := ∞) (by simp)
  have he := hd.fderiv_right (m := ∞) (by simp)
  have hf := he.fderiv_right (m := ∞) (by simp)
  let d (t : ℝ) := fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (c t) (v t) a a -
      fderiv ℝ (fderiv ℝ f) (c t) (v t) (c t)
  have hder : deriv (fun t => form f (c t) a a) =ᶠ[𝓝 (0 : ℝ)] d := by
    have hc' : Tendsto c (𝓝 0) (𝓝 x) := hc ▸ (dc 0).continuousAt
    filter_upwards [hc'.eventually ((h.of_le (show 3 ≤ (∞ : WithTop ℕ∞) by simp)).eventually
      (by simp))] with t ht
    have h₁ := ht.fderiv_right (m := 2) (by norm_num)
    have h₂ := h₁.fderiv_right (m := 1) (by norm_num)
    have hA := (((h₂.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t (dc t)).clm_apply
      (hasDerivAt_const _ a)).clm_apply (hasDerivAt_const _ a)
    have hB := ((ht.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (dc t)).sub
      (((h₁.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (dc t)).clm_apply (dc t))
    refine ((hA.add (hB.mul_const ⟪a,a⟫)).congr_deriv ?_).deriv
    rw [ha]; simp [Function.comp_apply, d]
    ring
  change deriv (deriv (fun t => form f (c t) a a)) 0 = _
  rw [hder.deriv_eq]
  rw [← hc] at hf he
  have hA := ((((hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 (dc 0)).clm_apply
    dv).clm_apply (hasDerivAt_const _ a)).clm_apply (hasDerivAt_const _ a)
  have hB := (((he.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 (dc 0)).clm_apply
    dv).clm_apply (dc 0)
  refine ((hA.sub hB).congr_deriv ?_).deriv
  simp [Function.comp_apply, hc, hv]
  ring


private theorem third_rotate {f : Ambient n → ℝ} {x : Ambient n} (h : ContDiffAt ℝ ∞ f x)
    (a : Ambient n) : fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x a a x =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x x a a := by
  rw [third_swap (h.of_le (by simp)) a a x,
    (h.fderiv_right (m := ∞) (by simp)).isSymmSndFDerivAt (by simp) a x]



theorem difference {f : Ambient n → ℝ} {x a b : Ambient n}
    (h : ContDiffAt ℝ ∞ f x) (ha : ⟪a,a⟫ = 1) (hb : ⟪b,b⟫ = 1) :
    twice (fun t => form f (cos t • x + sin t • b) a a) -
      twice (fun t => form f (cos t • x + sin t • a) b b) =
      form f x a a - form f x b b := by
  rw [circle_second h ha,circle_second h hb,fourth_pairs h b a,
    third_rotate h a,third_rotate h b,form,form,ha,hb]
  ring

end PrincipalCommutation

namespace Path

variable (X : Path n) (x : X.Points) (j i : Fin n)

theorem diagonal_value :
    Newton.form (Spherical.extend (X.h x.1.val)) x.2.val
      (X.axis x i).val (X.axis x i).val = X.r x i := by
  have he := congrArg (fun Q => Q i i) (X.axis_diag x)
  simpa only [Matrix.of_apply,Matrix.diagonal_apply_eq] using he

theorem B_commute : X.B x j i = X.B x i j + X.r x i - X.r x j := by
  by_cases h : i = j
  · subst i
    ring
  have he : X.B x j i - X.B x i j = X.r x i - X.r x j := by
    rw [← X.diagonal_value x i,← X.diagonal_value x j]
    have hi : ⟪(X.axis x i).val,(X.axis x i).val⟫ = 1 := by rw [X.axis_inner,ite_eq_left rfl]
    have hj : ⟪(X.axis x j).val,(X.axis x j).val⟫ = 1 := by rw [X.axis_inner,ite_eq_left rfl]
    simp only [B,supportMatrix,Matrix.of_apply,parallelAxis,ite_eq_right h,
      ite_eq_right (Ne.symm h),geodesic,circle]
    exact PrincipalCommutation.difference ((X.M x.1.val).extend_smooth x.2) hi hj
  linarith only [he]

end Path

end Orlicz
