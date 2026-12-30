import Orlicz.Separation
import Orlicz.EvenFlow

/-! # A smooth speed with a flat term at the unit sphere -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Orlicz.Flat

/-- Derivative of expNegInvGlue, including at the origin. -/
def D (x : ℝ) := (x⁻¹) ^ 2 * expNegInvGlue x

theorem hasDerivAt_glue (x : ℝ) : HasDerivAt expNegInvGlue (D x) x := by
  simpa [D] using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 x

theorem D_smooth : ContDiff ℝ ∞ D := by
  have he : D = deriv expNegInvGlue := funext fun x => (hasDerivAt_glue x).deriv.symm
  rw [he]
  exact (contDiff_infty_iff_deriv.mp expNegInvGlue.contDiff).2

/-- The cut-off equals one on [1,2] and vanishes near zero and infinity. -/
def χ (s : ℝ) := Real.smoothTransition (4 * s - 2) * Real.smoothTransition (3 - s)

theorem χ_nonneg (s : ℝ) : 0 ≤ χ s :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

theorem χ_le (s : ℝ) : χ s ≤ 1 :=
  (mul_le_of_le_one_left (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)).trans
    (Real.smoothTransition.le_one _)

theorem χ_one {s : ℝ} (h : s ∈ Icc (1 : ℝ) 2) : χ s = 1 := by
  rw [χ, Real.smoothTransition.one_of_one_le (by linarith [h.1] : 1 ≤ 4 * s - 2),
    Real.smoothTransition.one_of_one_le (by linarith [h.2] : 1 ≤ 3 - s), one_mul]

theorem χ_smooth : ContDiff ℝ ∞ χ :=
  (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))

/-- The reciprocal of the speed. Near one the first summand in the parentheses
cancels the derivative of the volume. -/
def reciprocal (n : ℕ) (s : ℝ) := χ s * (s ^ n + D (s - 1)) + (1 - χ s) * s ^ (n + 1)

def speed (n : ℕ) (s : ℝ) := 1 / reciprocal n s

theorem reciprocal_pos (n : ℕ) {s : ℝ} (hs : 0 < s) : 0 < reciprocal n s := by
  have hd : 0 ≤ D (s - 1) := mul_nonneg (sq_nonneg _) (expNegInvGlue.nonneg _)
  unfold reciprocal
  rcases (χ_nonneg s).eq_or_lt with h | h
  · rw [← h, zero_mul, zero_add, sub_zero, one_mul]
    exact pow_pos hs _
  · exact add_pos_of_pos_of_nonneg (mul_pos h (add_pos_of_pos_of_nonneg (pow_pos hs _) hd))
      (mul_nonneg (sub_nonneg.mpr (χ_le _)) (pow_pos hs _).le)

theorem smooth (n : ℕ) : Speed (speed n) := by
  have hc : ContDiff ℝ ∞ (reciprocal n) :=
    (χ_smooth.mul ((contDiff_id.pow _).add
      (D_smooth.comp (contDiff_id.sub contDiff_const)))).add
        ((contDiff_const.sub χ_smooth).mul (contDiff_id.pow _))
  exact ⟨contDiffOn_const.div hc.contDiffOn (fun s hs => (reciprocal_pos n hs).ne'),
    fun _ hs => one_div_pos.mpr (reciprocal_pos n hs)⟩

theorem product (n : ℕ) {s : ℝ} (hs : 0 < s) (h : χ s = 0) : s ^ n * speed n s = s⁻¹ := by
  rw [speed, reciprocal, h, zero_mul, zero_add, sub_zero, one_mul, pow_succ]
  field_simp

theorem separation (n : ℕ) : SeparatedLimits (1 : Profile n) (speed n) := by
  let G := fun s : ℝ => (↑(s ^ n * speed n s) : EReal)
  have hl : Tendsto G atTop (𝓝 0) := by
    have hi : Tendsto (fun s : ℝ => (↑s⁻¹ : EReal)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, EReal.coe_zero] using!
        (continuous_coe_real_ereal.tendsto 0).comp tendsto_inv_atTop_zero
    apply hi.congr'
    filter_upwards [eventually_ge_atTop (3 : ℝ)] with s hs
    have h : χ s = 0 := by
      rw [χ, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hs), mul_zero]
    exact congrArg Real.toEReal (product n (by linarith : 0 < s) h).symm
  have hs : Tendsto G (𝓝[>] 0) (𝓝 ⊤) := by
    apply (EReal.tendsto_coe_atTop.comp tendsto_inv_nhdsGT_zero).congr'
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with s hs
    have h : χ s = 0 := by
      rw [χ, Real.smoothTransition.zero_of_nonpos (by linarith [hs.2] : 4 * s - 2 ≤ 0), zero_mul]
    exact congrArg Real.toEReal (product n hs.1 h).symm
  apply SeparatedLimits.of_pointwise (fun _ => zero_lt_one)
  intro u
  change limsup G atTop < ↑((1 : ℝ) / 1) ∧ (↑((1 : ℝ) / 1) : EReal) < liminf G (𝓝[>] 0)
  rw [hl.limsup_eq, hs.liminf_eq, div_one]
  exact ⟨EReal.coe_pos.mpr zero_lt_one, EReal.coe_lt_top _⟩

theorem inv_speed (n : ℕ) {s : ℝ} (hs : s ∈ Icc (1 : ℝ) 2) :
    1 / speed n s = s ^ n + D (s - 1) := by
  rw [speed, one_div, one_div, inv_inv, reciprocal, χ_one hs, one_mul, sub_self, zero_mul, add_zero]

theorem primitive (n : ℕ) {r : ℝ} (hr : r ∈ Icc (1 : ℝ) 2) :
    fromOne (speed n) r = (r ^ (n+1) - 1) / ((n : ℝ)+1) + expNegInvGlue (r-1) := by
  let F := fun s : ℝ => (s ^ (n+1) - 1) / ((n : ℝ)+1) + expNegInvGlue (s-1)
  have hd (s) (hs : s ∈ uIcc 1 r) : HasDerivAt F (1 / speed n s) s := by
    rw [uIcc_of_le hr.1] at hs
    rw [inv_speed n ⟨hs.1, hs.2.trans hr.2⟩]
    have h := (hasDerivAt_id' s).sub_const 1
    apply (((((hasDerivAt_id' s).pow (n+1)).sub_const 1).div_const ((n : ℝ)+1)).add
      ((hasDerivAt_glue (s-1)).comp s h)).congr_deriv
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, mul_one]
    field_simp
  have hi : IntervalIntegrable (fun s => 1 / speed n s) MeasureTheory.volume 1 r := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hr.1]
    exact (smooth n).inv_cont.mono (fun x hx => zero_lt_one.trans_le hx.1)
  unfold fromOne
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi, show F 1 = 0 by simp [F], sub_zero]

end Orlicz.Flat
