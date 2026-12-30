import Orlicz.PrincipalDerivative

noncomputable section
open Matrix ChristoffelMinkowski.GuanMa.Inverse Set Filter Topology
open scoped ContDiff
namespace Orlicz
namespace Principal

variable {n : ℕ} {A : ℝ → Sq n} {r : Fin n → ℝ}

private theorem entry_near {f : ℝ → ℝ} (h : ContDiffAt ℝ ∞ f 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt f (deriv f t) t := by
  filter_upwards [(h.of_le (show 1 ≤ (∞ : ℕ∞ω) by simp)).eventually (by simp)] with t ht
  exact (ht.differentiableAt one_ne_zero).hasDerivAt

private theorem squares (hA : SmoothAt A) :
    deriv (deriv (fun t => ∑ i, ∑ j, (A t i j)^2)) 0 =
      ∑ i, ∑ j, (2 * (first A i j)^2 + 2 * A 0 i j * second A i j) := by
  have he : deriv (fun t => ∑ i, ∑ j, (A t i j)^2) =ᶠ[𝓝 (0:ℝ)]
      fun t => ∑ i, ∑ j, 2 * A t i j * deriv (fun s => A s i j) t := by
    have hu := eventually_all.mpr fun i => eventually_all.mpr fun j => entry_near (hA i j)
    filter_upwards [hu] with t ht
    apply HasDerivAt.deriv
    refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
    simpa only [Nat.cast_ofNat,Nat.reduceSub,pow_one] using! (ht i j).pow 2
  rw [he.deriv_eq]
  have h₁ (i j) : HasDerivAt (fun t => A t i j) (first A i j) 0 :=
    (entry_near (hA i j)).self_of_nhds
  have h₂ (i j) : HasDerivAt (deriv (fun t => A t i j)) (second A i j) 0 :=
    (((hA i j).derivWithin (m:=∞) (by simp)).differentiableAt (by simp)).hasDerivAt
  apply HasDerivAt.deriv
  refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
  refine (((h₁ i j).const_mul 2).mul (h₂ i j)).congr_deriv ?_
  unfold first
  ring

/-- Twice differentiating the squared norm of the inverse, at a parameter
where the given orthonormal frame diagonalizes the original matrix. -/
theorem squared_hessian (hA : SmoothAt A) (hr : ∀ i, 0 < r i) (h₀ : A 0 = diagonal r)
    (hs : ∀ i j, first A i j = first A j i) :
    deriv (deriv (fun t => ∑ i, ∑ j, (A⁻¹ t i j)^2)) 0 =
      ∑ i, (-2 * ((r i)⁻¹)^3 * second A i i +
        4 * ((r i)⁻¹)^3 * (∑ j, (r j)⁻¹ * (first A i j)^2) +
        2 * ∑ j, ((r i)⁻¹)^2 * ((r j)⁻¹)^2 * (first A i j)^2) := by
  rw [squares (inv_smooth hA (det_ne hr h₀))]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [inv_zero hr h₀,diagonal_apply,Pi.inv_apply,mul_ite,mul_zero,ite_mul,zero_mul,
    Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rw [add_comm]
  congr 1
  · rw [second_inv hA hr h₀ hs]
    have he (j) : (first A i j)^2 / r j = (r j)⁻¹ * (first A i j)^2 := by
      rw [div_eq_mul_inv,mul_comm]
    simp only [he,div_eq_mul_inv,← inv_pow]
    ring
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [first_inv hA hr h₀]
    simp only [div_eq_mul_inv,mul_inv]
    ring

end Principal

end Orlicz
