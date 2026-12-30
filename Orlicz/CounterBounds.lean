import Orlicz.CounterFlat
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Estimates on the interval between consecutive radii -/

noncomputable section
open Set Filter Topology
namespace Orlicz.Counter

theorem eta_mono {u x : ℝ} (hu : 0 < u) (h : u ≤ x) : eta u ≤ eta x := by
  have hx := hu.trans_le h
  rw [eta, eta, Real.exp_le_exp, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [pow_le_pow_left₀ hu.le h 4]

theorem ell_mono {u x : ℝ} (hu : 0 < u) (h : u ≤ x) : ell u ≤ ell x :=
  Real.sqrt_le_sqrt (eta_mono hu h)

theorem inv_bound {x u : ℝ} (hx : 0 < x) (h : x/2 ≤ u) : u⁻¹ ≤ 2*x⁻¹ := by
  have hu : 0 < u := by linarith
  field_simp
  linarith

theorem eta_loss {u x : ℝ} (hx : 0 < x) (h : x/2 ≤ u) (h' : u < x) :
    eta x - eta u ≤ 128 * eta x * (x⁻¹)^5 * (x-u) := by
  have hu : 0 < u := by linarith
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope eta (fun z => 4 * eta z * (z⁻¹)^5)
    h' (fun y hy => (eta_deriv (hu.trans_le hy.1)).continuousAt.continuousWithinAt)
    (fun y hy => eta_deriv (hu.trans hy.1))
  rw [← (eq_div_iff (sub_pos.mpr h').ne').mp he]
  have hc' := hu.trans hc.1
  calc
    _ ≤ 4 * eta x * (2*x⁻¹)^5 * (x-u) := by
      have := eta_pos x
      have := sub_pos.mpr h'
      gcongr
      · exact eta_mono hc' hc.2.le
      · exact inv_bound hx (h.trans hc.1.le)
    _ = _ := by ring

theorem shrink {u x T : ℝ} (hx : 0 < x) (ht : 0 < T)
    (hs : 1024*T*err 5 x ≤ 1) (hm : 4*T*err 1 x ≤ 1)
    (lo : -2*T*eta x ≤ u-x) (hi : u-x ≤ -T*eta x/2) :
    x/2 ≤ u ∧ u < x ∧ 3/4 * eta x ≤ eta u ∧
      T/2 * eta x * (x⁻¹)^5 * ell x ≤ ell x - ell u := by
  have hx' := eta_pos x
  have h : x/2 ≤ u := by
    rw [err,pow_one] at hm
    field_simp at hm
    linarith
  have h' : u < x := by linarith [mul_pos ht hx']
  have hu : 0 < u := by linarith
  have hlu : 3/4 * eta x ≤ eta u := by
    have hh := eta_loss hx h h'
    have h₁ := mul_le_mul_of_nonneg_left (show x-u ≤ 2*T*eta x by linarith)
      (by positivity : 0 ≤ 128 * eta x * (x⁻¹)^5)
    have h₂ := mul_le_mul_of_nonneg_right hs hx'.le
    unfold err at h₂
    linarith
  refine ⟨h,h',hlu,?_⟩
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope ell (fun z => 2 * ell z * (z⁻¹)^5)
    h' (fun y hy => (ell_deriv (hu.trans_le hy.1)).continuousAt.continuousWithinAt)
    (fun y hy => ell_deriv (hu.trans hy.1))
  have hle : ell x ≤ 2 * ell c := by
    have hc' := eta_mono hu hc.1.le
    nlinarith [ell_sq x,ell_sq c,ell_pos c,ell_pos x,eta_pos x]
  rw [← (eq_div_iff (sub_pos.mpr h').ne').mp he]
  have hcx := hu.trans hc.1
  have he' := ell_pos c
  calc
    _ = ell x * (x⁻¹)^5 * (T * eta x / 2) := by ring
    _ ≤ _ := by
      gcongr
      · exact hc.2.le
      · linarith

theorem err_lower (m : ℕ) {u x : ℝ} (hu : 0 < u) (h : u ≤ x)
    (hl : 3/4 * eta x ≤ eta u) : 3/4 * err m x ≤ err m u := by
  unfold err
  rw [← mul_assoc]
  have hx := hu.trans_le h
  have := eta_pos u
  gcongr

theorem gamma' (a : ℝ) {x : ℝ} (hx : 0 < x) :
    deriv (gamma a) x = a * (Real.cos (Real.log x) * x⁻¹) :=
  (gamma_deriv a hx).deriv

theorem gamma_bound (a : ℝ) {x : ℝ} (hx : 0 < x) :
    |deriv (gamma a) x| ≤ |a| * x⁻¹ := by
  rw [gamma' a hx, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hx)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (inv_pos.mpr hx).le (Real.abs_cos_le_one _)) (abs_nonneg _)

theorem gamma_change (a : ℝ) {x c : ℝ} (hx : 0 < x) (h : x/2 ≤ c) (h' : c < x) :
    |deriv (gamma a) c - deriv (gamma a) x| ≤ 4*|a| * (x⁻¹)^2*(x-c) := by
  have hc : 0 < c := by linarith
  obtain ⟨d,hd,he⟩ := exists_hasDerivAt_eq_slope Real.log (fun z => z⁻¹)
    h' (fun y hy => (Real.continuousAt_log (hc.trans_le hy.1).ne').continuousWithinAt)
    (fun y hy => Real.hasDerivAt_log (hc.trans hy.1).ne')
  have hp := sub_pos.mpr h'
  have hc' := inv_bound hx h
  have hd' := inv_bound hx (h.trans hd.1.le)
  have he' := (eq_div_iff hp.ne').mp he
  have hlog : |Real.cos (Real.log c) - Real.cos (Real.log x)| ≤ 2*x⁻¹*(x-c) := by
    rw [abs_sub_comm]
    refine (Real.abs_cos_sub_cos_le _ _).trans ?_
    have := hc.trans hd.1
    rw [← he',abs_of_pos (by positivity)]
    gcongr
  have hci : |c⁻¹-x⁻¹| ≤ 2*(x⁻¹)^2*(x-c) := by
    rw [abs_of_nonneg (sub_nonneg.mpr (inv_anti₀ hc h'.le))]
    calc
      _ = c⁻¹ * (x⁻¹*(x-c)) := by field_simp
      _ ≤ 2*x⁻¹ * (x⁻¹*(x-c)) := by gcongr
      _ = _ := by ring
  rw [gamma' a hc, gamma' a hx, ← mul_sub, abs_mul]
  have de : Real.cos (Real.log c)*c⁻¹ - Real.cos (Real.log x)*x⁻¹ =
      Real.cos (Real.log c)*(c⁻¹-x⁻¹) + (Real.cos (Real.log c)-Real.cos (Real.log x))*x⁻¹ :=
    by ring
  rw [de]
  calc
    _ ≤ |a| * (1*(2*(x⁻¹)^2*(x-c)) + (2*x⁻¹*(x-c))*x⁻¹) := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_mul,abs_of_pos (inv_pos.mpr hx)]
      gcongr
      exact Real.abs_cos_le_one _
    _ = _ := by ring

theorem gamma_remainder (a : ℝ) {x u : ℝ} (hx : 0 < x) (h : x/2 ≤ u) (h' : u < x) :
    |gamma a u - gamma a x - deriv (gamma a) x * (u-x)| ≤
      4*|a| * (x⁻¹)^2*(x-u)^2 := by
  have hu : 0 < u := by linarith
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope (gamma a) (deriv (gamma a))
    h' (fun y hy => (gamma_deriv a (hu.trans_le hy.1)).continuousAt.continuousWithinAt)
    (fun y hy => (gamma_deriv a (hu.trans hy.1)).differentiableAt.hasDerivAt)
  have hp := sub_pos.mpr h'
  have hh : gamma a u - gamma a x - deriv (gamma a) x * (u-x) =
      -(deriv (gamma a) c - deriv (gamma a) x) * (x-u) := by
    linarith [(eq_div_iff hp.ne').mp he]
  rw [hh,abs_mul,abs_neg,abs_of_pos hp, pow_two (x-u), ← mul_assoc]
  gcongr
  exact (gamma_change a hx (h.trans hc.1.le) hc.2).trans
    (mul_le_mul_of_nonneg_left (by linarith [hc.1]) (by positivity))

end Orlicz.Counter
