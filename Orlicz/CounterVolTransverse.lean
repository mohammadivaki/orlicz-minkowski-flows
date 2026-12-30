import Orlicz.CounterVolVelocity

/-! # The transverse estimate

The quadratic remainder in the angular increment can be included in
the coefficient of η x⁻³ z² since |z| ≤ √η ≤ x⁴ for x small.
-/

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Orlicz.Counter

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 650000

namespace Vol

variable {a b d x y z C : ℝ} {K : Phase → Pair} {F : ℝ → Pair} {B : ℝ × ℝ → Mat}

theorem gamma_rate (a : ℝ) (hx : 0 < x) :
    |deriv (gamma a) x| ≤ |a| * x⁻¹ := by
  rw [(gamma_deriv a hx).deriv,abs_mul,abs_mul,abs_of_pos (inv_pos.mpr hx)]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left
    (inv_pos.mpr hx).le (Real.abs_cos_le_one _)) (abs_nonneg _)

theorem leading_nonneg (h : MetricData B (graph a x)) (hx : 0 < x) :
    0 ≤ (deriv (gamma a) x * (B (graph a x))⁻¹ 0 0 - (B (graph a x))⁻¹ 1 0) *
      main B a x := by
  rw [h.transverse,main]
  change 0 ≤ coeff B a x 1 / _ * _
  rw [show coeff B a x 1 / (B (graph a x)).det * (4 * err 5 x * coeff B a x 1) =
    4 * err 5 x * coeff B a x 1 ^ 2 / (B (graph a x)).det by ring]
  exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (err_pos _ hx).le)
    (sq_nonneg _)) h.det.le

private theorem angular_algebra {A D r s p q m l : ℝ}
    (h : 0 ≤ (d*A-D)*m) (hv : q - d*p = 0)
    (h1 : |r - p + A*m*z| ≤ l) (h2 : |s - q + D*m*z| ≤ l) :
    -(1+|d|)*l*|z| ≤ z*(s-d*r) := by
  have he : |(s - q + D*m*z) - d*(r - p + A*m*z)| ≤ (1+|d|)*l := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,add_mul,one_mul]
    exact add_le_add h2 (mul_le_mul_of_nonneg_left h1 (abs_nonneg d))
  have hg := mul_le_mul_of_nonneg_left he (abs_nonneg z)
  rw [← abs_mul] at hg
  have hp := mul_nonneg h (sq_nonneg z)
  have ht := congrArg (fun u => z*u) hv
  linarith only [(abs_le.mp hg).1,hp,ht]

namespace Estimates

variable (P : Estimates a b K F B C)
include P

theorem transverse (h : Tube a b x z) :
    -(1+|a|) * (13*C^2) * err 3 x * z^2 ≤
      z*(velocity B K F x (gamma a x+z) 1 -
        deriv (gamma a) x * velocity B K F x (gamma a x+z) 0) := by
  have h0 : velocity B K F x (gamma a x) 1 -
      deriv (gamma a) x * velocity B K F x (gamma a x) 0 = 0 := by
    rw [P.on_graph h.mem]
    simp
    ring
  have h1 := angular_algebra (leading_nonneg (P.invert h.mem) h.mem.1)
    h0 (P.remainder h 0) (P.remainder h 1)
  apply le_trans _ h1
  have hl : (1+|deriv (gamma a) x|)*err 2 x ≤ (1+|a|)*err 3 x := by
    have hu := err_le (m:=2) (n:=3) (by decide) h.mem.1 (h.mem.2.le.trans P.size)
    rw [add_mul,add_mul,one_mul,one_mul]
    refine add_le_add hu ((mul_le_mul_of_nonneg_right
      (gamma_rate a h.mem.1) (err_pos _ h.mem.1).le).trans_eq ?_)
    unfold err
    ring
  have ht := mul_le_mul_of_nonneg_right hl (show 0 ≤ 13*C^2*z^2 by positivity)
  have he : |z| * |z| = z^2 := by rw [← sq,sq_abs]
  rw [mul_assoc (-(1+|deriv (gamma a) x|)),mul_assoc (13*C^2*err 2 x),he]
  linarith only [ht]

theorem angular_small (r : ℝ) (hr : 0 < r) :
    ∀ᶠ x in 𝓝[>] (0:ℝ), ∀ z, |z| ≤ ell x → |velocity B K F x (gamma a x+z) 1| < r := by
  have hv : Tendsto (fun x => 17*C^2*err 2 x + |a| * err 1 x) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((err_tendsto 2).const_mul (17*C^2)).add ((err_tendsto 1).const_mul |a|)
  filter_upwards [hv.eventually (gt_mem_nhds hr),in_tube P.positive P.pos] with t ht he
  intro u hu
  have H := he u hu
  apply lt_of_le_of_lt _ ht
  have h1 := P.change_bound H 1
  have h2 : |velocity B K F t (gamma a t) 1| ≤ |a| * err 1 t := by
    rw [P.on_graph H.mem]
    change |-(eta t * deriv (gamma a) t)| ≤ _
    rw [abs_neg,abs_mul,abs_of_pos (eta_pos t)]
    exact (mul_le_mul_of_nonneg_left (gamma_rate a H.mem.1) (eta_pos _).le).trans_eq
      (by unfold err; ring)
  have hl := mul_le_mul_of_nonneg_left H.size (show 0 ≤ 17*C^2 by positivity)
  rw [← mul_assoc] at hl
  have he := abs_sub_le (velocity B K F t (gamma a t+u) 1) (velocity B K F t (gamma a t) 1) (0:ℝ)
  rw [sub_zero,sub_zero] at he
  exact he.trans (add_le_add (h1.trans hl) h2)

theorem final_bound :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ x in 𝓝[>] (0:ℝ), ∀ z, |z| ≤ ell x →
      |velocity B K F x (gamma a x+z) 0 + eta x| ≤ L*eta x*(x⁻¹)^6*|z| ∧
      -L*eta x*(x⁻¹)^3*z^2 ≤ z*(velocity B K F x (gamma a x+z) 1 -
        deriv (gamma a) x * velocity B K F x (gamma a x+z) 0) := by
  let L := max (17*C^2) ((1+|a|)*(13*C^2))
  have hc := P.posC
  refine ⟨L,lt_of_lt_of_le (by positivity) (le_max_left _ _),?_⟩
  filter_upwards [in_tube P.positive P.pos] with t ht
  intro u hu
  have H := ht u hu
  constructor
  · have hh := P.change_bound H 0
    rw [P.on_graph H.mem] at hh
    change |_ - -(eta t * 1)| ≤ _ at hh
    rw [mul_one,sub_neg_eq_add] at hh
    have hL : 17*C^2 ≤ L := le_max_left _ _
    exact hh.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hL
      (err_pos _ H.mem.1).le) (abs_nonneg _)).trans_eq (by unfold err; ring))
  · have hL : (1+|a|)*(13*C^2) ≤ L := le_max_right _ _
    apply le_trans _ (P.transverse H)
    have H' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hL
      (err_pos 3 H.mem.1).le) (sq_nonneg u)
    unfold err at H' ⊢
    linarith only [H']

end Estimates
end Vol

end Orlicz.Counter
