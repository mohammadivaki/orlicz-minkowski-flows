import Orlicz.CounterVolUniform

/-! # Bounds for the changes in the two components of the gradient -/

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Orlicz.Counter

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 650000

namespace Vol

variable {a b d x y z C : ℝ} {K : Phase → Pair} {F : ℝ → Pair} {B : ℝ × ℝ → Mat}

def main (B : ℝ × ℝ → Mat) (a x : ℝ) :=
  4 * err 5 x * coeff B a x 1

structure Estimates (a b : ℝ) (K : Phase → Pair) (F : ℝ → Pair) (B : ℝ × ℝ → Mat)
    (C : ℝ) : Prop extends Plan a b K F B where
  large : 1 ≤ C
  coef_le : ∀ i, ∀ x ∈ Ioo 0 b, |coef B a i (phase x)| ≤ C
  inverse_le : ∀ i j, ∀ x ∈ Ioo 0 b, ∀ z, |z| ≤ a →
      |(B (graph a x))⁻¹ i j| ≤ C ∧
      |(B (x,gamma a x+z))⁻¹ i j - (B (graph a x))⁻¹ i j| ≤ C * |z|
  derivative_le : ∀ t ∈ Ioo 0 b,
      |edge (ky K) F t (gamma a t) - main B a t| ≤ C * err 2 t
  moment_le : ∀ x ∈ Ioo 0 b, ∀ y ∈ angles a,
      |moment (ky K) F x y| ≤ C * err 1 x ∧
      |moment (ky (kx K)) F x y| ≤ C * err 1 x ∧
      |moment (ky (ky K)) F x y| ≤ C * err 1 x ∧
      |edge (ky (ky K)) F x y| ≤ C * err 6 x

theorem Plan.established (P : Plan a b K F B) : ∃ C, Estimates a b K F B C := by
  obtain ⟨D,_,hD⟩ := P.endpoint_bound
  have hc : ∀ᶠ C : ℝ in atTop, ∀ i, ∀ x ∈ Ioo 0 b, |coef B a i (phase x)| ≤ C := by
    refine eventually_all.mpr fun i => ?_
    obtain ⟨R,_,hR⟩ := smooth_bound (coef_smooth (j:=0) P.good i)
    exact (eventually_ge_atTop R).mono fun _ h _ hx => (hR _ hx).trans h
  have H : ∀ᶠ C : ℝ in atTop, Estimates a b K F B C := by
    have h := ky_smooth (j:=2) P.smooth
    have k := kx_smooth (j:=2) P.smooth
    filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop D,hc,P.matrices,
      P.estimates h.continuous,P.estimates (ky_smooth (j:=1) k).continuous,
      P.estimates (ky_smooth (j:=1) h).continuous] with C hC hd he hm hh hk hl
    exact ⟨P,hC,he,hm,(fun _ hx => (hD _ hx).trans
      (mul_le_mul_of_nonneg_right hd (err_pos _ hx.1).le)),fun _ hx _ hy =>
        ⟨(hh _ hx _ hy).1,(hk _ hx _ hy).1,hl _ hx _ hy⟩⟩
  exact H.exists

structure Tube (a b x z : ℝ) : Prop where
  mem : x ∈ Ioo 0 b
  angle : |z| ≤ a
  size : err 6 x * |z| ≤ err 2 x

theorem in_tube (ha : 0 < a) (hb : 0 < b) :
    ∀ᶠ x in 𝓝[>] (0:ℝ), ∀ z, |z| ≤ ell x → Tube a b x z := by
  filter_upwards [Ioo_mem_nhdsGT hb,ell_tendsto.eventually (gt_mem_nhds ha),
    (ell_mul_tendsto 4).eventually (gt_mem_nhds zero_lt_one)] with x hx h1 h2
  intro z hz
  refine ⟨hx,hz.trans h1.le,?_⟩
  calc
    _ ≤ err 6 x * ell x := mul_le_mul_of_nonneg_left hz (err_pos _ hx.1).le
    _ = err 2 x * (ell x * x⁻¹^4) := by unfold err; ring
    _ ≤ err 2 x := mul_le_of_le_one_right (err_pos _ hx.1).le h2.le

theorem Tube.angles (h : Tube a b x z) (ha : 0 < a) (hy : |y-gamma a x| ≤ |z|) :
    y ∈ Vol.angles a := by
  simpa only [add_sub_cancel] using angle_in ha x (hy.trans h.angle)

theorem Tube.nearer (h : Tube a b x z) (hu : |y| ≤ |z|) : Tube a b x y :=
  ⟨h.mem,hu.trans h.angle,
    (mul_le_mul_of_nonneg_left hu (err_pos _ h.mem.1).le).trans h.size⟩

namespace Estimates

variable (P : Estimates a b K F B C) (h : Tube a b x z)
include P

theorem posC : 0 < C := zero_lt_one.trans_le P.large

theorem coeff_le (hx : x ∈ Ioo 0 b) (i : Fin 2) :
    |eta x * coeff B a x i| ≤ C * err 1 x := by
  have he : eta x * coeff B a x i = coef B a i (phase x) * err 1 x := by
    rw [coef_value _ _ _ hx.1,err]
    have := hx.1
    field_simp
  rw [he,abs_mul,abs_of_pos (err_pos _ hx.1)]
  exact mul_le_mul_of_nonneg_right (P.coef_le _ _ hx) (err_pos _ hx.1).le

theorem main_le (hx : x ∈ Ioo 0 b) : |main B a x| ≤ 4 * C * err 6 x := by
  have he : main B a x = 4 * coef B a 1 (phase x) * err 6 x := by
    rw [main,coef_value _ _ _ hx.1]
    have := hx.1
    unfold err
    field_simp
  rw [he,abs_mul,abs_mul,abs_of_pos (err_pos _ hx.1),abs_of_pos (by norm_num : (0:ℝ)<4)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (P.coef_le _ _ hx) (by norm_num)) (err_pos _ hx.1).le

include h

theorem edge_change :
    |edge (ky K) F x (gamma a x+z) - main B a x| ≤ 2*C*err 2 x := by
  have he : |edge (ky K) F x (gamma a x+z) - edge (ky K) F x (gamma a x)| ≤
      C * err 6 x * |z| := by
    apply diff_estimate (h:=edge (ky (ky K)) F x)
    · exact fun _ _ => row_derivative (y_deriv (j:=1) (ky_smooth (j:=2) P.smooth) _ _ _) _
    exact fun _ ht => (P.moment_le _ h.mem _ (h.angles P.positive ht)).2.2.2
  apply (abs_sub_le _ (edge (ky K) F x (gamma a x)) _).trans
  linarith only [he,P.derivative_le _ h.mem,mul_le_mul_of_nonneg_left h.size P.posC.le]

theorem x_change :
    |partialX K F x (gamma a x+z) - partialX K F x (gamma a x) - main B a x * z| ≤
      3*C*err 2 x*|z| := by
  let G := fun t => moment (ky (kx K)) F x t + edge (ky K) F x t
  apply linear_estimate (h:=G)
  · intro t _
    exact (moment_y (j:=1) (kx_smooth (j:=2) P.smooth) P.cont h.mem.1 t).add
      (row_derivative (y_deriv (j:=2) P.smooth _ _ _) _)
  intro t ht
  have he := P.edge_change (h.nearer ht)
  rw [add_sub_cancel] at he
  have hm := (P.moment_le _ h.mem _ (h.angles P.positive ht)).2.1
  unfold G
  rw [add_sub_assoc]
  apply (abs_add_le _ _).trans
  have hL := mul_le_mul_of_nonneg_left
    (err_le (m:=1) (n:=2) (by decide) h.mem.1 (h.mem.2.le.trans P.size)) P.posC.le
  linarith only [he,hm,hL]

theorem y_change :
    |partialY K F x (gamma a x+z) - partialY K F x (gamma a x)| ≤ C*err 2 x*|z| := by
  apply diff_estimate (h:=moment (ky (ky K)) F x)
  · exact fun t _ => moment_y (j:=1) (ky_smooth (j:=2) P.smooth) P.cont h.mem.1 t
  intro t ht
  exact (P.moment_le _ h.mem _ (h.angles P.positive ht)).2.2.1.trans
    (mul_le_mul_of_nonneg_left
      (err_le (by decide) h.mem.1 (h.mem.2.le.trans P.size)) P.posC.le)

end Estimates
end Vol

end Orlicz.Counter
