import Orlicz.PrincipalDerivative
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

noncomputable section
open Matrix ChristoffelMinkowski.GuanMa.Inverse Set Filter Topology
open scoped ContDiff
namespace Orlicz
namespace Principal

variable {n : ℕ} {A : ℝ → Sq n} {r : Fin n → ℝ}

/-- Jacobi's formula at an arbitrary nonsingular matrix, by translation
and multiplication by the inverse of its value at the base point. -/
theorem log_derivative {t : ℝ}
    (hA : ∀ i j, ContDiffAt ℝ ∞ (fun s => A s i j) t)
    (hu : (A t).det ≠ 0) :
    HasDerivAt (fun s => Real.log (A s).det)
      (∑ i, ∑ j, A⁻¹ t i j * deriv (fun s => A s j i) t) t := by
  let Q : ℝ → Sq n := fun s => (A t)⁻¹ * A (t + s)
  have hc : HasDerivAt (fun s : ℝ => t + s) 1 0 :=
    (hasDerivAt_id' 0).const_add t
  have hQ : SmoothAt Q := by
    intro i j
    simp only [Q, Matrix.mul_apply]
    refine ContDiffAt.sum fun p _ => contDiffAt_const.mul ?_
    have h := hA p j
    conv at h => rhs; rw [← add_zero t]
    exact h.comp (f:=fun s => t + s) 0 (contDiffAt_const.add contDiffAt_id)
  have h₀ : Q 0 = diagonal (fun _ => 1) := by
    simp only [Q,add_zero,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hu),diagonal_one]
  have h₁ (i : Fin n) : first Q i i =
      ∑ j, A⁻¹ t i j * deriv (fun s => A s j i) t := by
    unfold first
    simp only [Q, Matrix.mul_apply, Pi.inv_apply]
    apply HasDerivAt.deriv
    refine HasDerivAt.fun_sum fun j _ => HasDerivAt.const_mul _ ?_
    have hd := ((hA j i).differentiableAt (by simp)).hasDerivAt
    simpa only [mul_one, Function.comp_def] using hd.comp_of_eq 0 hc (by simp)
  have hd := determinant_time hQ (fun _ => zero_lt_one) h₀
  simp only [h₁,h₀,diagonal_one,det_one,inv_one,one_mul] at hd
  have he (s : ℝ) : (A s).det = (A t).det * (Q (s - t)).det := by
    rw [← det_mul]
    simp only [Q, ← mul_assoc, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hu), one_mul,
      add_sub_cancel]
  have hs := hd.comp_of_eq t ((hasDerivAt_id' t).sub_const t) (by simp)
  have hz : HasDerivAt (fun s => (A s).det)
      ((A t).det * ∑ i, ∑ j, A⁻¹ t i j * deriv (fun s => A s j i) t) t := by
    rw [show (fun s => (A s).det) = _ from funext he]
    simpa only [Function.comp_def, mul_one] using hs.const_mul (A t).det
  exact (hz.log hu).congr_deriv (mul_div_cancel_left₀ _ hu)

theorem log_hessian
    (hA : ∀ t i j, ContDiffAt ℝ ∞ (fun s => A s i j) t)
    (hu : ∀ t, (A t).det ≠ 0)
    (hr : ∀ i, 0 < r i) (h₀ : A 0 = diagonal r)
    (hs : ∀ i j, first A i j = first A j i) :
    deriv (deriv (fun t => Real.log (A t).det)) 0 =
      (∑ i, (r i)⁻¹ * second A i i) -
      ∑ i, ∑ j, (r i)⁻¹ * (r j)⁻¹ * (first A i j)^2 := by
  have hd (t) := (log_derivative (A:=A) (t:=t) (hA t) (hu t)).deriv
  rw [funext hd]
  have hI := inv_smooth (A:=A) (hA 0) (hu 0)
  have h₁ (i j) : HasDerivAt (fun t => A⁻¹ t i j) (first A⁻¹ i j) 0 :=
    ((hI i j).differentiableAt (by simp)).hasDerivAt
  have h₂ (i j) : HasDerivAt (deriv (fun t => A t i j)) (second A i j) 0 :=
    (((hA 0 i j).derivWithin (m:=∞) (by simp)).differentiableAt (by simp)).hasDerivAt
  apply HasDerivAt.deriv
  refine (HasDerivAt.fun_sum (u:=Finset.univ) fun i _ =>
    HasDerivAt.fun_sum (u:=Finset.univ) fun j _ => (h₁ i j).mul (h₂ j i)).congr_deriv ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [inv_zero hr h₀, diagonal_apply, Pi.inv_apply, ite_mul, zero_mul,
    Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [add_comm, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => ?_)
  change first A⁻¹ i j * first A j i = _
  rw [first_inv (hA 0) hr h₀,hs j i]
  simp only [div_eq_mul_inv,mul_inv]
  ring

end Principal

end Orlicz
