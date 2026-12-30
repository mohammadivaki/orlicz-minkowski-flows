import Orlicz.FlatScalar

/-! # The prescribed angular motion in the counterexample to Theorem 2.3 -/

noncomputable section
open Set Filter Topology
namespace Orlicz.Counter

def eta (x : ℝ) : ℝ := Real.exp (-1 / x^4)
def gamma (a x : ℝ) : ℝ := a * Real.sin (Real.log x)
def ell (x : ℝ) : ℝ := Real.sqrt (eta x)
def err (m : ℕ) (x : ℝ) : ℝ := eta x * (x⁻¹)^m

theorem eta_pos (x : ℝ) : 0 < eta x := Real.exp_pos _
theorem ell_pos (x : ℝ) : 0 < ell x := Real.sqrt_pos.mpr (eta_pos x)
theorem ell_sq (x : ℝ) : ell x ^ 2 = eta x := Real.sq_sqrt (eta_pos x).le
theorem err_pos (m : ℕ) {x : ℝ} (hx : 0 < x) : 0 < err m x :=
  mul_pos (eta_pos x) (pow_pos (inv_pos.mpr hx) _)

theorem eta_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt eta (4 * eta x * (x⁻¹)^5) x := by
  convert ((hasDerivAt_const x (-1 : ℝ)).div ((hasDerivAt_id' x).pow 4) (pow_ne_zero _ hx.ne')).exp using 1
  · rfl
  simp only [eta, Pi.div_apply, Pi.pow_apply]
  field_simp
  ring

theorem gamma_deriv (a : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (gamma a) (a * (Real.cos (Real.log x) * x⁻¹)) x :=
  (Real.hasDerivAt_log hx.ne').sin.const_mul a

theorem ell_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt ell (2 * ell x * (x⁻¹)^5) x := by
  have hh := ell_pos x
  convert (eta_deriv hx).sqrt (eta_pos x).ne' using 1
  · rfl
  change 2 * ell x * (x⁻¹)^5 = 4 * eta x * (x⁻¹)^5 / (2 * ell x)
  rw [← ell_sq x]
  field_simp
  ring

theorem ell_mul_tendsto (m : ℕ) :
    Tendsto (fun x : ℝ => ell x * (x⁻¹)^m) (𝓝[>] 0) (𝓝 0) := by
  have ht := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m).comp
    (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact (mul_pos (ell_pos x) (pow_pos (inv_pos.mpr hx) _)).le
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with x hx
  change ell x * (x⁻¹)^m ≤ (x⁻¹)^m * Real.exp (-(x⁻¹))
  rw [mul_comm (ell x)]
  apply mul_le_mul_of_nonneg_left _ (pow_pos (inv_pos.mpr hx.1) _).le
  rw [ell, eta, ← Real.exp_half, Real.exp_le_exp]
  have hp := hx.1
  have hl := pow_le_pow_left₀ hp.le hx.2.le 3
  field_simp
  nlinarith

theorem ell_tendsto : Tendsto ell (𝓝[>] 0) (𝓝 0) := by
  simpa using ell_mul_tendsto 0

theorem err_tendsto (m : ℕ) : Tendsto (err m) (𝓝[>] 0) (𝓝 0) := by
  unfold err
  simpa only [← mul_assoc, ← sq, ell_sq, zero_pow (by decide : 2 ≠ 0)] using
    (ell_tendsto.mul (ell_mul_tendsto m))

theorem eta_tendsto : Tendsto eta (𝓝[>] 0) (𝓝 0) := by
  have h := err_tendsto 0
  unfold err at h
  simpa using h

end Orlicz.Counter
