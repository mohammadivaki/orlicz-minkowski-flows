import Orlicz.CounterStep

/-! # The angular boundary of the region in Section 5 -/

noncomputable section
open Set Filter Topology
namespace Orlicz.Counter

variable {a T C D : ℝ} {m : ℕ}

def allowance (T x : ℝ) := T/16 * eta x * (x⁻¹)^5 * ell x

theorem allowance_pos (ht : 0 < T) {x : ℝ} (hx : 0 < x) : 0 < allowance T x := by
  have := eta_pos x
  have := ell_pos x
  unfold allowance
  positivity

theorem quadratic_bound (ht : 0 < T) (D : ℝ) (k : ℕ) :
    ∀ᶠ x in 𝓝[>] (0:ℝ), D * eta x ^ 2 * (x⁻¹)^k ≤ allowance T x := by
  filter_upwards [eventually_ell D k (show 0 < T/16 by positivity),
    Ioo_mem_nhdsGT zero_lt_one] with x h hx
  have hp := eta_pos x
  have hl := ell_pos x
  have hx' : 0 < x := hx.1
  have h₅ : 1 ≤ (x⁻¹)^5 := one_le_pow₀ (one_le_inv₀ hx' |>.mpr hx.2.le)
  calc
    _ = D * (ell x * (x⁻¹)^k) * (eta x * ell x) := by rw [← ell_sq x]; ring
    _ ≤ T/16 * (eta x * ell x) := mul_le_mul_of_nonneg_right h.le (by positivity)
    _ ≤ _ := by
      unfold allowance
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) h₅) hl.le

theorem cubic_bound (ht : 0 < T) (C : ℝ) :
    ∀ᶠ x in 𝓝[>] (0:ℝ), T * (C * eta x * (x⁻¹)^3 * ell x^2) ≤
      allowance T x * ell x := by
  have h : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have h' := (h.pow 2).const_mul C
  norm_num at h'
  filter_upwards [self_mem_nhdsWithin, h'.eventually
    (gt_mem_nhds (show (0:ℝ) < 1/16 by norm_num))] with x hx hh
  have hp : 0 < x := hx
  have he := eta_pos x
  calc
    _ = C * x^2 * (T * eta x * (x⁻¹)^5 * ell x^2) := by field_simp
    _ ≤ 1/16 * (T * eta x * (x⁻¹)^5 * ell x^2) :=
      mul_le_mul_of_nonneg_right (le_of_lt hh) (by positivity)
    _ = _ := by unfold allowance; ring

private theorem abs_product {x z b r L : ℝ} (hz : |z| = ell x) (hr : |b| ≤ r)
    (h : r ≤ L) : -(L * ell x) ≤ z*b ∧ z*b ≤ L * ell x := by
  apply abs_le.mp
  rw [abs_mul,hz,mul_comm]
  exact mul_le_mul_of_nonneg_right (hr.trans h) (ell_pos x).le

set_option maxHeartbeats 800000 in
theorem angular_step (ht : 0 < T) (a C D : ℝ) (m N : ℕ) :
    ∀ᶠ x in 𝓝[>] (0:ℝ), ∀ z b d u v : ℝ, |z| = ell x →
      z*(d - deriv (gamma a) x * b) ≥
        -C*eta x*(x⁻¹)^3*z^2 - C*eta x*(x⁻¹)^N*|z| ^3 →
      -2*T*eta x ≤ u-x → u-x ≤ -T*eta x/2 →
      |u-x-T*b| ≤ D * err (m+2) x^2 →
      |v-(gamma a x+z)-T*d| ≤ D * err (m+2) x^2 →
      ell u * ell x < z * (v-gamma a u) := by
  filter_upwards [self_mem_nhdsWithin, quadratic_bound ht D (2*(m+2)),
    quadratic_bound ht (|a| * D) (2*(m+2)+1), quadratic_bound ht (16*|a| * T^2) 2,
    quadratic_bound ht (T*C) N, cubic_bound ht C,
    eventually_err (1024*T) 5 zero_lt_one, eventually_err (4*T) 1 zero_lt_one]
    with x hx h1 h2 h3 h4 h5 hs hm
  intro z b d u v hz hU lo hi he₁ he₂
  have hp : 0 < x := hx
  have he := eta_pos x
  have hl := ell_pos x
  obtain ⟨hlow,hu,_,hsh⟩ := shrink hp ht hs.le hm.le lo hi
  have hdz : z^2 = ell x^2 := by rw [← hz, sq_abs]
  have h₁ := (abs_product hz he₂ (L := allowance T x) (by
    rw [err_sq]
    unfold err
    convert h1 using 1
    ring)).1
  have h₂ : z * (deriv (gamma a) x * (u-x-T*b)) ≤ allowance T x * ell x := by
    refine (abs_product hz (r := |a| * x⁻¹ * (D * err (m+2) x^2)) ?_ ?_).2
    · rw [abs_mul]
      exact mul_le_mul (gamma_bound a hp) he₁ (abs_nonneg _) (by positivity)
    · rw [err_sq]
      unfold err
      convert h2 using 1
      rw [pow_succ]
      ring
  have h₃ : z * (gamma a u - gamma a x - deriv (gamma a) x * (u-x)) ≤
      allowance T x * ell x := by
    refine (abs_product hz (gamma_remainder a hp hlow hu) ?_).2
    have hh : (x-u)^2 ≤ (2*T*eta x)^2 := by
      gcongr; linarith
    refine (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 4*|a| * (x⁻¹)^2)).trans ?_
    convert h3 using 1
    ring
  have h₄ : T*(C*eta x*(x⁻¹)^N*|z| ^3) ≤ allowance T x * ell x := by
    rw [hz,pow_succ,ell_sq]
    convert mul_le_mul_of_nonneg_right h4 hl.le using 1
    ring
  have h₅ := h5
  rw [← hdz] at h₅
  have h₆ : 8 * allowance T x * ell x ≤ (ell x-ell u)*ell x := by
    unfold allowance
    convert mul_le_mul_of_nonneg_right hsh hl.le using 1
    ring
  have h₇ := mul_pos (allowance_pos ht hp) hl
  have hu' := mul_le_mul_of_nonneg_left hU ht.le
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,hu',hdz]

end Orlicz.Counter
