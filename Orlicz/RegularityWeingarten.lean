import Orlicz.RegularityEvolution

/-! # Evolution of the squared norm of the Weingarten map

We compute in a principal frame and write W for the sum of the squares
of the principal curvatures. For the determinant, the two nonnegative
quadratic forms in the Codazzi tensor each control one copy of the
square of the gradient of log W, by the Cauchy–Schwarz inequality.
-/

noncomputable section
namespace Orlicz.Regularity
open Finset
variable {X : Type} {n : ℕ} {h σ η : X → ℝ} {r : X → Fin n → ℝ} {f : X → ℝ} {ϕ : ℝ → ℝ}

namespace Flow
variable (F : Flow n h σ η r f ϕ)

def lapR (x : X) (i : Fin n) := ∑ j, κ r x j * F.B x j i

def jacobi (x : X) (i : Fin n) :=
  ∑ j, ∑ k, κ r x j * κ r x k * (F.A x i j k)^2

def inverseGrad (x : X) (i : Fin n) :=
  ∑ j, ∑ k, κ r x j * (κ r x i)^2 * (κ r x k)^2 * (F.A x j i k)^2

def diagGrad (x : X) (i : Fin n) :=
  ∑ j, κ r x j * (κ r x i)^4 * (F.A x j i i)^2

include F

theorem detHess_trace (x : X) (i : Fin n) :
    F.H (fun z => Real.log (σ z)) x i =
    F.lapR x i + n - r x i * T r x - F.jacobi x i := by
  rw [F.detHess]
  simp only [mul_sub,mul_add,F.cancel,sum_sub_distrib,sum_add_distrib,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,← sum_mul,lapR,jacobi,T]
  ring

theorem speed_hess (x : X) (i : Fin n) :
    F.H (V h σ f ϕ) x i = V h σ f ϕ x * (F.H (fun y => Real.log (θ h f ϕ y)) x i +
      F.lapR x i + n - r x i * T r x - F.jacobi x i +
      (F.G (V h σ f ϕ) x i / V h σ f ϕ x)^2) := by
  have he : (fun y => Real.log (V h σ f ϕ y) - Real.log (σ y)) =
      (fun y => Real.log (θ h f ϕ y)) := by
    funext y
    rw [V,Real.log_mul (F.pθ y).ne' (F.pσ y).ne',add_sub_cancel_right]
  have h₀ := (F.subD (F.log F.sV F.pV) (F.log F.sσ F.pσ) x i).2.2
  rw [he,(F.logD F.sV F.pV x i).2, F.detHess_trace] at h₀
  have ht : F.H (V h σ f ϕ) x i / V h σ f ϕ x =
      F.H (fun y => Real.log (θ h f ϕ y)) x i +
      F.lapR x i + n - r x i * T r x - F.jacobi x i +
      (F.G (V h σ f ϕ) x i / V h σ f ϕ x)^2 := by linarith only [h₀]
  rw [← ht, mul_div_cancel₀ _ (F.pV x).ne']

theorem trace_W (x : X) :
    (∑ j, κ r x j * F.H (W r) x j) =
    ∑ i, (-2 * (κ r x i)^3 * F.lapR x i + 4 * (κ r x i)^3 * F.jacobi x i +
      2 * F.inverseGrad x i) := by
  simp only [F.normHess, mul_sum, lapR, jacobi, inverseGrad]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_add,mul_add]
  apply congrArg₂ (· + ·)
  · apply congrArg₂ (· + ·)
    · ring
    · simp only [mul_sum]
      apply sum_congr rfl
      intro k _
      rw [F.codazzi x j i k]
      ring
  · simp only [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    ring

theorem LW (x : X) : F.L (W r) x =
    2 * ∑ i, (V h σ f ϕ x * ((κ r x i)^2 * T r x -
      (κ r x i)^3 * ((n+1 : ℝ) + F.H (fun y => Real.log (θ h f ϕ y)) x i) -
      (κ r x i)^3 * (F.jacobi x i + (F.G (V h σ f ϕ) x i / V h σ f ϕ x)^2) -
      F.inverseGrad x i) + η x * (κ r x i)^2) := by
  rw [L, F.normTime,F.trace_W,mul_sum,mul_sum,← sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [F.dt_r,F.speed_hess]
  have hz : (κ r x i)^3 * r x i = (κ r x i)^2 := by
    rw [pow_succ, mul_assoc, F.cancel, mul_one]
  linear_combination 2 * (V h σ f ϕ x * T r x + η x) * hz

theorem jacobi_ge (x : X) (i : Fin n) :
    F.diagGrad x i ≤ (κ r x i)^3 * F.jacobi x i := by
  unfold jacobi diagGrad
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  rw [F.codazzi x j i i]
  have he := single_le_sum (s:=univ) (f:=fun k => κ r x j * κ r x k * (F.A x i j k)^2)
    (fun k _ => mul_nonneg (mul_pos (F.pκ x j) (F.pκ x k)).le (sq_nonneg _)) (mem_univ i)
  apply le_trans _ (mul_le_mul_of_nonneg_left he (pow_pos (F.pκ x i) 3).le)
  exact le_of_eq (by ring)

theorem inverseGrad_ge (x : X) (i : Fin n) :
    F.diagGrad x i ≤ F.inverseGrad x i := by
  apply sum_le_sum
  intro j _
  refine le_trans ?_ (single_le_sum (f:=fun k =>
    κ r x j * (κ r x i)^2 * (κ r x k)^2 * (F.A x j i k)^2)
    (fun k _ => mul_nonneg (mul_nonneg (mul_nonneg (F.pκ x j).le (sq_nonneg _))
      (sq_nonneg _)) (sq_nonneg _)) (mem_univ i))
  exact le_of_eq (by ring)

/-- The Cauchy–Schwarz inequality in each direction j. -/
theorem norm_grad_bound (x : X) :
    (∑ j, κ r x j * (F.G (W r) x j / W r x)^2) ≤ 4 * (∑ i, F.diagGrad x i) / W r x := by
  unfold diagGrad
  rw [sum_comm (f:=fun i j => κ r x j * (κ r x i)^4 * (F.A x j i i)^2),
      mul_sum, sum_div]
  refine sum_le_sum fun j _ => ?_
  have h₁ := sum_mul_sq_le_sq_mul_sq univ (κ r x) (fun i => (κ r x i)^2 * F.A x j i i)
  have he : (∑ i, (κ r x i)^3 * F.A x j i i)^2 ≤
      W r x * (∑ i, (κ r x i)^4 * (F.A x j i i)^2) := by
    simpa only [W,← mul_assoc,← pow_succ', mul_pow,← pow_mul, Nat.reduceMul] using h₁
  rw [F.normGrad]
  have h₂ : (∑ i, κ r x j * (κ r x i)^4 * (F.A x j i i)^2) =
      κ r x j * ∑ i, (κ r x i)^4 * (F.A x j i i)^2 := by
    simp only [mul_sum,mul_assoc]
  rw [h₂]
  have hp := F.pW x
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left he (F.pκ x j).le]

theorem LW_le {C : ℝ} (K : Coefficients F.toFrame h η r f ϕ C) (x : X) :
    F.L (W r) x ≤ 2 * (V h σ f ϕ x * (W r x * ((1+C) * T r x + C) -
      2 * (∑ i, F.diagGrad x i)) + η x * W r x) := by
  rw [F.LW]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  simp only [W,sum_mul,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ (F.pV x).le
  have hp := F.pκ x i
  have he := mul_le_mul_of_nonneg_left (K.hessian x i) (pow_pos hp 3).le
  have hz : (κ r x i)^3 * r x i = (κ r x i)^2 := by
    rw [pow_succ, mul_assoc, F.cancel, mul_one]
  have ht : κ r x i ≤ T r x := single_le_sum (f:=κ r x) (fun j _ => (F.pκ x j).le) (mem_univ i)
  have hc : 0 < C := zero_lt_one.trans_le K.one
  have h₁ := mul_le_mul_of_nonneg_left ht (mul_pos hc (pow_pos hp 2)).le
  have h₂ := mul_nonneg (pow_pos hp 3).le (sq_nonneg (F.G (V h σ f ϕ) x i / V h σ f ϕ x))
  linarith only [F.jacobi_ge x i,F.inverseGrad_ge x i,he,congrArg (C * ·) hz,h₁,h₂]

theorem L_logW {C : ℝ} (K : Coefficients F.toFrame h η r f ϕ C) (x : X) :
    F.L (fun y => Real.log (W r y)) x / 2 ≤
      V h σ f ϕ x * ((1+C) * T r x + C) + η x := by
  rw [F.Llog F.sW F.pW]
  apply le_trans (div_le_div_of_nonneg_right
    (add_le_add (div_le_div_of_nonneg_right (F.LW_le K x) (F.pW x).le)
    (mul_le_mul_of_nonneg_left (F.norm_grad_bound x) (F.pV x).le)) (by norm_num : (0:ℝ) ≤ 2))
  have hp := F.pW x
  apply le_of_eq
  field_simp
  ring

end Flow
end Orlicz.Regularity
