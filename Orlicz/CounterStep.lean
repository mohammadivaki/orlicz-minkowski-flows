import Orlicz.CounterBounds
import Orlicz.CounterTimeStep

/-! # The next radius and the expanding and contracting coordinates -/

noncomputable section
open Set Filter Topology
namespace Orlicz.Counter

variable {a T C D : ℝ} {m : ℕ}

theorem eventually_err (C : ℝ) (m : ℕ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ x in 𝓝[>] (0:ℝ), C * err m x < b := by
  have hh := (err_tendsto m).const_mul C
  rw [mul_zero] at hh
  exact hh.eventually (gt_mem_nhds hb)

theorem eventually_ell (C : ℝ) (m : ℕ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ x in 𝓝[>] (0:ℝ), C * (ell x * (x⁻¹)^m) < b := by
  have hh := (ell_mul_tendsto m).const_mul C
  rw [mul_zero] at hh
  exact hh.eventually (gt_mem_nhds hb)

theorem err_sq (m : ℕ) (x : ℝ) : err m x ^ 2 = err (2*m) x * eta x := by
  rw [mul_comm 2 m]
  unfold err
  rw [pow_mul]
  ring

theorem err_previous (m : ℕ) {x : ℝ} (hp : 0 < x) :
    err m x = x^2 * err (m+2) x := by
  unfold err
  rw [pow_add]
  field_simp

theorem eventual_size (D : ℝ) (m : ℕ) :
    ∀ᶠ x in 𝓝[>] (0:ℝ), D * (err m x + err (m+2) x ^ 2) ≤ err (m+2) x/8 := by
  have hx : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have ht := (((hx.pow 2).add (err_tendsto (m+2))).const_mul D)
  norm_num only [zero_pow,zero_add,mul_zero] at ht
  filter_upwards [self_mem_nhdsWithin, ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1 / 8))]
    with x hx h
  have he := mul_le_mul_of_nonneg_right (le_of_lt (show D*(x^2 + err (m+2) x) < 1/8 from h))
    (err_pos (m+2) hx).le
  rw [err_previous m hx]
  linarith

theorem err_upper (m : ℕ) (_ht : 0 < T) :
    ∀ᶠ x in 𝓝[>] (0:ℝ), ∀ u, x/2 ≤ u → u < x → -2*T*eta x ≤ u-x →
      err m u ≤ 2 * err m x := by
  have hh := ((tendsto_const_nhds (x := (1:ℝ))).sub
    ((err_tendsto 1).const_mul (2*T)))
  rw [mul_zero,sub_zero] at hh
  have hh' := hh.pow m
  rw [one_pow] at hh'
  filter_upwards [self_mem_nhdsWithin, hh.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1)),
    hh'.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1))] with x hx h h'
  intro u hu hu' hl
  have hx' : 0 < x := hx
  have hu₀ : 0 < u := by linarith
  have h₁ : 1 - 2*T*err 1 x ≤ u/x := by
    rw [err,pow_one]
    field_simp
    linarith
  have h₂ : (1:ℝ)/2 ≤ (u/x)^m := (le_of_lt (show (1:ℝ)/2 <
    (1 - 2*T*err 1 x)^m from h')).trans (pow_le_pow_left₀
      (le_trans (by norm_num : (0:ℝ) ≤ 1/2) (le_of_lt h)) h₁ _)
  have h₃ : (u⁻¹)^m ≤ 2*(x⁻¹)^m := by
    rw [div_pow] at h₂
    rw [inv_pow, inv_pow]
    field_simp at h₂ ⊢
    linarith
  calc
    _ ≤ eta x * (2*(x⁻¹)^m) := mul_le_mul (eta_mono hu₀ hu'.le) h₃
      (by positivity) (eta_pos x).le
    _ = _ := by unfold err; ring

theorem radial_step (ht : 0 < T) (C D : ℝ) (m : ℕ) :
    ∀ᶠ x in 𝓝[>] (0:ℝ), ∀ z u b : ℝ, |z| ≤ ell x →
      |b + eta x| ≤ C * eta x * (x⁻¹)^6 * |z| →
      |u-x-T*b| ≤ D * err (m+2) x^2 →
      -2*T*eta x ≤ u-x ∧ u-x ≤ -T*eta x/2 := by
  filter_upwards [eventually_ell |C| 6 (show (0:ℝ) < 1/4 by norm_num),
    eventually_err D (2*(m+2)) (show (0:ℝ) < T/4 by positivity),
    self_mem_nhdsWithin] with x h₁ h₂ hx
  intro z u b hz hb hu
  have hp := eta_pos x
  have hx' : 0 < x := hx
  have hl : |b + eta x| ≤ eta x / 4 := calc
    _ ≤ C * eta x * (x⁻¹)^6 * |z| := hb
    _ ≤ |C| * eta x * (x⁻¹)^6 * ell x := by
      have hh := ell_pos x
      gcongr
      exact le_abs_self _
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right h₁.le hp.le]
  rw [err_sq] at hu
  have hh := mul_le_mul_of_nonneg_right h₂.le hp.le
  constructor
  · linarith [(abs_le.mp hu).1, mul_le_mul_of_nonneg_left (abs_le.mp hl).1 ht.le,
      mul_pos ht hp]
  · linarith [(abs_le.mp hu).2, mul_le_mul_of_nonneg_left (abs_le.mp hl).2 ht.le]

end Orlicz.Counter
