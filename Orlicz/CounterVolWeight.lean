import Orlicz.CounterVolIntegral
import Orlicz.CounterFlat
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! # The weighted norm for the equation of the second kind -/

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Orlicz.Counter

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 650000

namespace Vol

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b x : ℝ}

theorem err_cont (m : ℕ) {x : ℝ} (hx : 0 < x) : ContinuousAt (err m) x :=
  (eta_deriv hx).continuousAt.mul ((continuousAt_id.inv₀ hx.ne').pow m)

theorem weight_cont (m : ℕ) (hm : 0 < m) : ContinuousOn (err m) (Ici 0) := by
  intro t ht
  rcases (mem_Ici.mp ht).eq_or_lt with he|ht'
  · subst t
    rw [← continuousWithinAt_Ioi_iff_Ici,ContinuousWithinAt]
    simpa only [show err m 0 = 0 by simp [err,zero_pow hm.ne']] using err_tendsto m
  exact (err_cont m ht').continuousWithinAt

theorem primitive (hx : 0 < x) (hb : x ≤ 1) : (∫ s in (0:ℝ)..x, err 6 s) ≤ err 1 x := by
  let r := fun t => 4 * err 6 t - err 2 t
  have hc : ContinuousOn r (Ici 0) := (continuousOn_const.mul
    (weight_cont 6 (by decide))).sub (weight_cont 2 (by decide))
  have hd (t) (ht : t ∈ Ioo 0 x) : HasDerivAt (err 1) (r t) t := by
    have H := (eta_deriv ht.1).mul (hasDerivAt_inv ht.1.ne')
    unfold r err
    simp only [pow_one]
    apply H.congr_deriv
    ring
  have hi : IntervalIntegrable r volume 0 x := ContinuousOn.intervalIntegrable (by
    rw [uIcc_of_le hx.le]; exact hc.mono Icc_subset_Ici_self)
  have hj : IntervalIntegrable (err 6) volume 0 x := ContinuousOn.intervalIntegrable (by
    rw [uIcc_of_le hx.le]; exact (weight_cont 6 (by decide)).mono Icc_subset_Ici_self)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.le
    ((weight_cont 1 (by decide)).mono Icc_subset_Ici_self) hd hi
  rw [show err 1 0 = 0 by simp [err],sub_zero] at he
  refine le_trans (intervalIntegral.integral_mono_on_of_le_Ioo hx.le hj hi ?_) he.le
  intro t ht
  have hp := err_pos 6 ht.1
  have hm : err 2 t ≤ err 6 t := mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (one_le_inv₀ ht.1 |>.mpr (ht.2.le.trans hb)) (by decide)) (eta_pos t).le
  unfold r
  linarith

theorem weighted_integral {f : ℝ → E} {C : ℝ} (hx : 0 < x) (hb : x ≤ 1)
    (hc : 0 ≤ C) (hf : ContinuousOn f (Icc 0 x))
    (h : ∀ s ∈ Ioo 0 x, ‖f s‖ ≤ C * err 6 s) :
    ‖∫ s in (0:ℝ)..x, f s‖ ≤ C * err 1 x := by
  have hi : IntervalIntegrable (fun s => ‖f s‖) volume 0 x :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hx.le]; exact hf.norm)
  have hj : IntervalIntegrable (fun s => C * err 6 s) volume 0 x :=
    ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le hx.le]
      exact continuousOn_const.mul ((weight_cont 6 (by decide)).mono Icc_subset_Ici_self))
  apply le_trans ((intervalIntegral.norm_integral_le_integral_norm hx.le).trans
    (intervalIntegral.integral_mono_on_of_le_Ioo hx.le hi hj h))
  rw [intervalIntegral.integral_const_mul]
  exact mul_le_mul_of_nonneg_left (primitive hx hb) hc

abbrev Space (b : ℝ) (E : Type) [NormedAddCommGroup E] :=
  BoundedContinuousFunction (Ioo 0 b) E

def scaled (w : Space b E) (s : ℝ) : E :=
  if hs : s ∈ Ioo 0 b then err 6 s • w ⟨s,hs⟩ else 0

theorem scaled_value (w : Space b E) (hx : x ∈ Ioo 0 b) :
    scaled w x = err 6 x • w ⟨x,hx⟩ := dite_eq_left hx

theorem scaled_bound (w : Space b E) (hx : x ∈ Ioo 0 b) :
    ‖scaled w x‖ ≤ ‖w‖ * err 6 x := by
  rw [scaled_value w hx,norm_smul,Real.norm_eq_abs,abs_of_pos (err_pos _ hx.1),mul_comm]
  exact mul_le_mul_of_nonneg_right (w.norm_coe_le_norm _) (err_pos _ hx.1).le

theorem scaled_sub (w v : Space b E) : scaled (w-v) = scaled w - scaled v := by
  funext t
  by_cases h : t ∈ Ioo 0 b
  · rw [Pi.sub_apply,scaled_value _ h,scaled_value _ h,scaled_value _ h]
    exact smul_sub _ _ _
  simp [scaled,h]

theorem scaled_cont (w : Space b E) : ContinuousOn (scaled w) (Ico 0 b) := by
  have ho : ContinuousOn (scaled w) (Ioo 0 b) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have he : Continuous (fun t : Ioo (0:ℝ) b => err 6 t.val) :=
      continuous_iff_continuousAt.mpr fun t =>
        (err_cont 6 t.prop.1).comp continuous_subtypeVal.continuousAt
    exact (he.smul w.continuous).congr fun t => (scaled_value w t.prop).symm
  intro t ht
  rcases ht.1.eq_or_lt with he|h
  · subst t
    refine ContinuousWithinAt.mono ?_ Ico_subset_Ici_self
    rw [← continuousWithinAt_Ioi_iff_Ici,ContinuousWithinAt,show scaled w 0 = 0 by simp [scaled]]
    apply squeeze_zero_norm' _ (show Tendsto (fun s => ‖w‖ * err 6 s) (𝓝[>] 0) (𝓝 0) by
      simpa using (err_tendsto 6).const_mul ‖w‖)
    exact (eventually_mem_set.mpr (Ioo_mem_nhdsGT ht.2)).mono fun _ hs => scaled_bound w hs
  exact (ho.continuousAt (isOpen_Ioo.mem_nhds ⟨h,ht.2⟩)).continuousWithinAt

end Vol

end Orlicz.Counter
