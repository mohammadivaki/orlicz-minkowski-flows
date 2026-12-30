import Orlicz.CounterVolMoments

/-! # The prescribed gradient on the oscillating graph -/

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Orlicz.Counter

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 650000

namespace Vol

variable {a b d x y z : ℝ} {K M : Phase → Pair} {F : ℝ → Pair} {B : ℝ × ℝ → Mat}
    {j : ℕ}

def board (a b : ℝ) := Icc 0 b ×ˢ Icc (-(2*a)) (2*a)

theorem graph_angle (a x : ℝ) (ha : 0 < a) : |gamma a x| ≤ a := by
  rw [gamma,abs_mul,abs_of_pos ha]
  exact mul_le_of_le_one_right ha.le (Real.abs_sin_le_one _)

theorem graph_box (ha : 0 < a) (hp : ∀ p ∈ board a b, MetricData B p) : Good B a b := by
  intro p h
  apply hp
  refine ⟨h.1,?_⟩
  change a * p.2.1 ∈ Icc (-(2*a)) (2*a)
  obtain ⟨hl,hu⟩ := h.2.1
  constructor <;> nlinarith

structure Plan (a b : ℝ) (K : Phase → Pair) (F : ℝ → Pair) (B : ℝ × ℝ → Mat) : Prop where
  positive : 0 < a
  size : b ≤ 1
  pos : 0 < b
  metric : ∀ p ∈ board a b, MetricData B p
  smooth : ContDiff ℝ (3:ℕ) K
  cont : Continuous F
  bound : ∃ D : ℝ, 0 ≤ D ∧ ∀ t ∈ Ioo 0 b, ‖F t‖ ≤ D * err 6 t
  derivative : prescribes b (two a K) F (target B a)

namespace Plan

variable (P : Plan a b K F B)

include P in
theorem good : Good B a b := graph_box P.positive P.metric

include P in
theorem invert (hx : x ∈ Ioo 0 b) : MetricData B (graph a x) :=
  P.good _ (phase_mem hx)

include P in
theorem response_le {L : Phase × ℝ → Op Pair} (h : Kernel b j L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioo 0 b, ‖response L F t‖ ≤ C * err 1 t := by
  obtain ⟨D,hd,hD⟩ := P.bound
  obtain ⟨C,hc,hC⟩ := kernel_bound h
  refine ⟨C*D,mul_nonneg hc hd,fun t ht => ?_⟩
  have hs := Icc_subset_Ico_right (b:=0) ht.2
  exact action_le (Q:=along L) hc hd (((along_cont h).uncurry_left t ht).mono hs)
    P.cont.continuousOn (fun s hh => hC _ ht _ (hs (Ioo_subset_Icc_self hh)))
    (fun s hh => hD _ ⟨hh.1,hh.2.trans ht.2⟩) ht.1 (ht.2.le.trans P.size)

include P in
theorem system_kernel : Kernel b 2 (two a K) :=
  fun _ _ => (two_smooth (j:=2) a P.smooth).contDiffAt

include P in
theorem response_component (x : ℝ) (i : Fin 2) :
    response (two a K) F x i =
      ∫ s in (0:ℝ)..x, two a K (phase x,s) (F s) i := by
  have hi : IntervalIntegrable (fun s => two a K (phase x,s) (F s)) volume 0 x :=
    (((two_smooth (j:=2) a P.smooth).continuous.comp
      (continuous_const.prodMk continuous_id)).clm_apply P.cont).intervalIntegrable _ _
  exact ((proj i).intervalIntegral_comp_comm hi).symm

include P in
theorem first (x : ℝ) :
    response (two a K) F x 0 = moment K F x (gamma a x) := by
  rw [P.response_component]
  simp only [two,rows_zero]
  rfl

include P in
theorem second (x : ℝ) :
    response (two a K) F x 1 = partialY K F x (gamma a x) := by
  rw [P.response_component]
  simp only [two,rows_one]
  rfl

include P in
theorem second_value (hx : x ∈ Ioo 0 b) :
    partialY K F x (gamma a x) = eta x * coeff B a x 1 := by
  let G := fun t => response (two a K) F t 1
  let H := fun t => err 1 t * coef B a 1 (phase t)
  have he (t) (ht : t ∈ Ioo 0 b) : HasDerivAt G (err 6 t * target B a (phase t) 1) t :=
    (proj 1).hasFDerivAt.comp_hasDerivAt t (P.derivative t ht)
  have hh (t) (ht : t ∈ Ioo 0 b) : HasDerivAt H (err 6 t * target B a (phase t) 1) t :=
    target_derivative P.good ht
  obtain ⟨v,hv⟩ := isOpen_Ioo.exists_eq_add_of_deriv_eq isPreconnected_Ioo
    (show DifferentiableOn ℝ G (Ioo 0 b) from fun t ht =>
      (he t ht).differentiableAt.differentiableWithinAt)
    (show DifferentiableOn ℝ H (Ioo 0 b) from fun t ht =>
      (hh t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (he t ht).deriv.trans (hh t ht).deriv.symm)
  obtain ⟨C,hc,hC⟩ := P.response_le P.system_kernel
  obtain ⟨D,hd,hD⟩ := smooth_bound (coef_smooth (j:=0) P.good 1)
  have hg : Tendsto G (𝓝[>] 0) (𝓝 0) := by
    apply squeeze_zero_norm' _ (show Tendsto (fun s => C * err 1 s) (𝓝[>] 0) (𝓝 0) by
      simpa using (err_tendsto 1).const_mul C)
    filter_upwards [Ioo_mem_nhdsGT P.pos] with t ht
    exact (norm_le_pi_norm _ (1:Fin 2)).trans (hC t ht)
  have hi : Tendsto H (𝓝[>] 0) (𝓝 0) := by
    apply squeeze_zero_norm' _ (show Tendsto (fun s => D * err 1 s) (𝓝[>] 0) (𝓝 0) by
      simpa using (err_tendsto 1).const_mul D)
    filter_upwards [Ioo_mem_nhdsGT P.pos] with t ht
    rw [show H t = _ from rfl,norm_mul,Real.norm_eq_abs,abs_of_pos (err_pos _ ht.1),mul_comm]
    exact mul_le_mul_of_nonneg_right (hD _ ht) (err_pos _ ht.1).le
  have h := tendsto_nhds_unique hg ((hi.add_const v).congr'
    ((eventually_mem_set.mpr (Ioo_mem_nhdsGT P.pos)).mono fun _ ht => (hv ht).symm))
  rw [zero_add] at h
  rw [← P.second,← angular_value _ _ hx.1]
  change G x = H x
  simpa only [← h,add_zero] using hv hx

include P in
theorem first_value (hx : x ∈ Ioo 0 b) :
    partialX K F x (gamma a x) = eta x * coeff B a x 0 := by
  have he : HasDerivAt (fun t => response (two a K) F t 0) (err 6 x * target B a (phase x) 0) x :=
    (proj 0).hasFDerivAt.comp_hasDerivAt x (P.derivative x hx)
  simp_rw [P.first] at he
  have hh := (graph_derivative (j:=2) P.smooth P.cont a hx.1).unique he
  rw [target_zero _ _ hx.1,P.second_value hx] at hh
  exact add_right_cancel hh

include P in
theorem endpoint_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioo 0 b,
      |edge (ky K) F t (gamma a t) - 4 * err 5 t * coeff B a t 1| ≤ C * err 2 t := by
  obtain ⟨C,hc,hC⟩ := P.response_le (diffK_smooth (j:=1) P.system_kernel)
  obtain ⟨D,hd,hD⟩ := smooth_bound (correction_smooth (j:=0) P.good)
  refine ⟨D+C,add_nonneg hd hc,fun t ht => ?_⟩
  have hv := congrFun ((response_deriv (j:=1) P.system_kernel P.cont.continuousOn ht).unique
    (P.derivative t ht)) 1
  let r := response (diffK (two a K)) F t 1
  change t⁻¹ * r + two a K (phase t,t) (F t) 1 = err 6 t * target B a (phase t) 1 at hv
  have hrow : two a K (phase t,t) (F t) 1 = edge (ky K) F t (gamma a t) := by
    simp only [two,rows_one,arg,phase,sub_self]
    rfl
  rw [hrow,target_one _ _ ht.1] at hv
  have hh : edge (ky K) F t (gamma a t) - 4 * err 5 t * coeff B a t 1 =
      correction B a (phase t) * err 2 t - r * t⁻¹ := by linarith
  rw [hh,add_mul]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_of_pos (err_pos _ ht.1),abs_of_pos (inv_pos.mpr ht.1)]
  have hr : |r| ≤ C * err 1 t :=
    (norm_le_pi_norm _ (1:Fin 2)).trans (hC t ht)
  apply add_le_add (mul_le_mul_of_nonneg_right (hD _ ht) (err_pos _ ht.1).le)
  refine (mul_le_mul_of_nonneg_right hr (inv_pos.mpr ht.1).le).trans_eq ?_
  unfold err
  ring

end Plan
end Vol

end Orlicz.Counter
