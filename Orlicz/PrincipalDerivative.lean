import ChristoffelMinkowski.GuanMaInverseMatrix
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Jacobi's formula and the derivative of the squared norm of the inverse -/

noncomputable section
open Matrix ChristoffelMinkowski.GuanMa.Inverse
open scoped ContDiff
namespace Orlicz.Principal

variable {n : ℕ} {A : ℝ → Sq n} {r : Fin n → ℝ}

theorem determinant_time (ha : SmoothAt A) (hr : ∀ i, 0 < r i) (h₀ : A 0 = diagonal r) :
    HasDerivAt (fun t => (A t).det) ((A 0).det * ∑ i, (r i)⁻¹ * first A i i) 0 := by
  classical
  have hd (i j) : HasDerivAt (fun t => A t i j) (first A i j) 0 :=
    ((ha i j).differentiableAt (by simp)).hasDerivAt
  have hp (σ : Equiv.Perm (Fin n)) :=
    (HasDerivAt.fun_finsetProd (u := Finset.univ) (fun i _ => hd (σ i) i)).const_mul
      (↑(Equiv.Perm.sign σ) : ℝ)
  simp only [show (A 0).det = ∏ i, r i by rw [h₀,det_diagonal]]
  simp only [Matrix.det_apply']
  apply (HasDerivAt.fun_sum (u := Finset.univ) (fun σ _ => hp σ)).congr_deriv
  simp only [smul_eq_mul,h₀]
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
  · simp only [map_one,Units.val_one,Int.cast_one,one_mul,Equiv.Perm.one_apply,
      Matrix.diagonal_apply_eq,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),mul_assoc,
      mul_inv_cancel_left₀ (hr i).ne']
  · intro σ _ hn
    rw [Finset.sum_eq_zero,mul_zero]
    intro i _
    have hex : ∃ j, j ≠ i ∧ σ j ≠ j := by
      by_contra! h
      apply hn
      apply Equiv.ext
      intro j
      change σ j = j
      by_cases hj : j = i
      · subst j
        by_contra h'
        exact h' (σ.injective (h (σ i) h'))
      exact h j hj
    obtain ⟨j,hj,h⟩ := hex
    rw [Finset.prod_eq_zero (f := fun x => diagonal r (σ x) x) (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩)
      (Matrix.diagonal_apply_ne r h),zero_mul]
  · simp

theorem squared_time (ha : SmoothAt A) (hr : ∀ i, 0 < r i) (h₀ : A 0 = diagonal r) :
    HasDerivAt (fun t => ∑ i, ∑ j, (A⁻¹ t i j)^2)
      (-2 * ∑ i, ((r i)⁻¹)^3 * first A i i) 0 := by
  have hd (i j) : HasDerivAt (fun t => A⁻¹ t i j) (first A⁻¹ i j) 0 :=
    (((inv_smooth ha (det_ne hr h₀)) i j).differentiableAt (by simp)).hasDerivAt
  apply (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
    HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => (hd i j).pow 2))).congr_deriv
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · rw [inv_zero hr h₀,diagonal_apply_eq,first_inv ha hr h₀]
    simp only [Pi.inv_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one]
    have := hr i
    field_simp
  · intro j _ hj
    rw [inv_zero hr h₀,diagonal_apply_ne _ (Ne.symm hj)]
    norm_num
  · simp

end Orlicz.Principal
