import Orlicz.CounterVolGraph

/-! # Uniform estimates on a compact rectangle -/

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Orlicz.Counter

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 650000

namespace Vol

variable {a b d x y z : ℝ} {K M : Phase → Pair} {F : ℝ → Pair} {B : ℝ × ℝ → Mat}
    {j : ℕ}

def angles (a : ℝ) := Icc (-(2*a)) (2*a)

theorem angle_in (ha : 0 < a) (x : ℝ) (hz : |z| ≤ a) : gamma a x + z ∈ angles a := by
  obtain ⟨hl,hu⟩ := abs_le.mp (graph_angle a x ha)
  obtain ⟨hzl,hzu⟩ := abs_le.mp hz
  constructor <;> linarith

theorem err_le {m n : ℕ} (hm : m ≤ n) (hx : 0 < x) (hx' : x ≤ 1) :
    err m x ≤ err n x :=
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ((one_le_inv₀ hx).mpr hx') hm) (eta_pos x).le

theorem diff_estimate {f h : ℝ → ℝ} {M : ℝ}
    (hd : ∀ t, |t-y| ≤ |z| → HasDerivAt f (h t) t)
    (hh : ∀ t, |t-y| ≤ |z| → |h t| ≤ M) :
    |f (y+z) - f y| ≤ M * |z| := by
  have hs (t) (ht : t ∈ uIcc y (y+z)) : |t-y| ≤ |z| := by
    have hu := Real.dist_le_of_mem_uIcc ht (left_mem_uIcc (a:=y) (b:=y+z))
    rw [dist_comm y _,Real.dist_eq,Real.dist_eq,add_sub_cancel_left] at hu
    exact hu
  have H := (convex_uIcc y (y+z)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=f) (f':=h) (fun t ht => (hd t (hs t ht)).hasDerivWithinAt)
    (fun t ht => show ‖h t‖ ≤ M from hh t (hs t ht)) left_mem_uIcc right_mem_uIcc
  simpa only [Real.norm_eq_abs,add_sub_cancel_left] using H

theorem linear_estimate {f h : ℝ → ℝ} {M d : ℝ}
    (hd : ∀ t, |t-y| ≤ |z| → HasDerivAt f (h t) t)
    (hh : ∀ t, |t-y| ≤ |z| → |h t - d| ≤ M) :
    |f (y+z) - f y - d*z| ≤ M * |z| := by
  have he := diff_estimate (f:=fun t => f t - d*t) (h:=fun t => h t - d)
    (y:=y) (z:=z) (M:=M) (fun t ht => by
      simpa only [mul_one] using! (hd t ht).sub ((hasDerivAt_id' t).const_mul d)) hh
  convert he using 2
  ring

variable (P : Plan a b K F B)

include P

theorem Plan.estimates {L : Phase → Pair} (h : Continuous L) :
    ∀ᶠ C : ℝ in atTop, ∀ x ∈ Ioo 0 b, ∀ y ∈ angles a,
      |moment L F x y| ≤ C * err 1 x ∧ |edge L F x y| ≤ C * err 6 x := by
  obtain ⟨D,hd,hD⟩ := P.bound
  have hc : IsCompact (Icc 0 b ×ˢ (angles a ×ˢ Icc 0 b)) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn (row.continuous.comp h).continuousOn
  have hm : 0 ≤ M := (norm_nonneg _).trans (hM (0,0,0)
    ⟨⟨le_rfl,P.pos.le⟩,⟨by linarith [P.positive],by linarith [P.positive]⟩,⟨le_rfl,P.pos.le⟩⟩)
  filter_upwards [eventually_ge_atTop (M*D)] with C hC
  intro t ht u hu
  have hL (s) (hs : s ∈ Icc 0 t) : ‖row (L (t,u,t-s))‖ ≤ M :=
    hM _ ⟨Ioo_subset_Icc_self ht,hu,sub_nonneg.mpr hs.2,(sub_le_self t hs.1).trans ht.2.le⟩
  have he (s) (hs : s ∈ Ioc 0 t) : ‖row (L (t,u,t-s)) (F s)‖ ≤ C * err 6 s := by
    apply (ContinuousLinearMap.le_opNorm _ _).trans
    have h' : s ∈ Ioo 0 b := ⟨hs.1,hs.2.trans_lt ht.2⟩
    refine (mul_le_mul (hL _ (Ioc_subset_Icc_self hs)) (hD _ h') (norm_nonneg _) hm).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hC (err_pos _ h'.1).le
  constructor
  · have hh : Continuous (fun s => row (L (t,u,t-s)) (F s)) :=
      (row.continuous.comp (h.comp (by fun_prop))).clm_apply P.cont
    exact weighted_integral ht.1 (ht.2.le.trans P.size) ((mul_nonneg hm hd).trans hC)
      hh.continuousOn fun s hs => he _ (Ioo_subset_Ioc_self hs)
  · simpa only [sub_self,edge,Real.norm_eq_abs] using he t ⟨ht.1,le_rfl⟩

theorem Plan.matrix (i j : Fin 2) :
    ∀ᶠ C : ℝ in atTop, ∀ x ∈ Ioo 0 b, ∀ z, |z| ≤ a →
      |(B (graph a x))⁻¹ i j| ≤ C ∧
      |(B (x,gamma a x+z))⁻¹ i j - (B (graph a x))⁻¹ i j| ≤ C * |z| := by
  let G := fun p : ℝ × ℝ => (B p)⁻¹ i j
  have hs (p) (hp : p ∈ board a b) : ContDiffAt ℝ ∞ G p := (P.metric p hp).inverse _ _
  have dc : ContinuousOn (fderiv ℝ G) (board a b) := fun p hp =>
    ((hs _ hp).fderiv_right (m:=∞) (by simp)).continuousAt.continuousWithinAt
  have hc : IsCompact (board a b) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨D,hD⟩ := hc.exists_bound_of_continuousOn dc
  obtain ⟨H,hH⟩ := hc.exists_bound_of_continuousOn
    (f:=G) (fun p hp => (hs _ hp).continuousAt.continuousWithinAt)
  filter_upwards [eventually_ge_atTop D,eventually_ge_atTop H] with C hC hC'
  intro t ht u hu
  have h0 : graph a t ∈ board a b := ⟨Ioo_subset_Icc_self ht,by
    simpa only [add_zero] using! angle_in (z:=0) P.positive t (by simpa using P.positive.le)⟩
  have h1 : (t,gamma a t+u) ∈ board a b := ⟨Ioo_subset_Icc_self ht,angle_in P.positive t hu⟩
  have hv : Convex ℝ (board a b) := (convex_Icc _ _).prod (convex_Icc _ _)
  have he := hv.norm_image_sub_le_of_norm_fderiv_le
    (fun p hp => (hs p hp).differentiableAt (by simp))
    (fun p hp => (hD p hp).trans hC) h0 h1
  refine ⟨(hH _ h0).trans hC',?_⟩
  simpa only [G,graph,Prod.mk_sub_mk,sub_self,add_sub_cancel_left,Prod.norm_def,norm_zero,
    max_eq_right (abs_nonneg u),Real.norm_eq_abs] using he

theorem Plan.matrices :
    ∀ᶠ C : ℝ in atTop, ∀ i j : Fin 2, ∀ x ∈ Ioo 0 b, ∀ z, |z| ≤ a →
      |(B (graph a x))⁻¹ i j| ≤ C ∧
      |(B (x,gamma a x+z))⁻¹ i j - (B (graph a x))⁻¹ i j| ≤ C * |z| :=
  eventually_all.mpr fun i => eventually_all.mpr fun j => P.matrix i j

end Vol

end Orlicz.Counter
