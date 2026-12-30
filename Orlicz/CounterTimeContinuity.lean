import Orlicz.CounterTimeLinear

/-! # Continuous dependence in a common ball of the parabolic space -/

noncomputable section
open Set Filter Topology
namespace Orlicz.Counter.Time

set_option maxHeartbeats 450000

variable {X Y I : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [TopologicalSpace I]
    {P : X → Y} {z : X} {D : X →L[ℝ] Y} {W : Y →L[ℝ] X}
    {K δ E : ℝ} {q : X}

structure Solved (P : X → Y) (z : X) (D : X →L[ℝ] Y) (W : Y →L[ℝ] X)
    (q : X) (K E : ℝ) (b : X) : Prop where
  size : ‖b‖ ≤ radius K * E
  fixed : b = q + W (P (z+b) - D (b-q))
  expansion : ‖b - (linear D W q + W (P z))‖ ≤ remainder K * E ^ 2

open Classical in
def result (P : X → Y) (z : X) (D : X →L[ℝ] Y) (W : Y →L[ℝ] X)
    (q : X) (K E : ℝ) :=
  if h : ∃ b, Solved P z D W q K E b then h.choose else 0

def tiny (K E : ℝ) := K * (K * (1 + radius K)) * E ≤ 1/2

structure Available (P : X → Y) (z : X) (D : X →L[ℝ] Y) (W : Y →L[ℝ] X)
    (q : X) (K δ E : ℝ) : Prop where
  bounds : Bounds P z D W K δ
  scales : δ ≤ E
  initial : ‖q‖ ≤ K * E
  small : tiny K E

theorem Available.solved [CompleteSpace X] (h : Available P z D W q K δ E) :
    Solved P z D W q K E (result P z D W q K E) := by
  obtain ⟨b,hb,hb',hb''⟩ := h.bounds.solve h.scales h.initial h.small
  have he : ∃ b, Solved P z D W q K E b := ⟨b,hb,hb',hb''⟩
  rw [result,dite_eq_left he]
  exact he.choose_spec

theorem Available.distance [CompleteSpace X] (h : Available P z D W q K δ E)
    {E' : ℝ} (ht : tiny K E') {b : X} (hb : ‖b‖ ≤ radius K * E') :
    ‖result P z D W q K E - b‖ ≤ 2 * ‖update P z D W q b - b‖ := by
  let a := result P z D W q K E
  have H := h.solved
  have hr := (radius_pos h.bounds.constant).le
  have hm : tiny K (max E E') := by
    rcases le_total E E' with hh|hh
    · rwa [max_eq_right hh]
    rw [max_eq_left hh]
    exact h.small
  have hl := h.bounds.update_lip (q:=q) (h.scales.trans (le_max_left E E'))
    (H.size.trans (mul_le_mul_of_nonneg_left (le_max_left E E') hr))
    (hb.trans (mul_le_mul_of_nonneg_left (le_max_right E E') hr))
  have he := hl.trans (mul_le_mul_of_nonneg_right hm (norm_nonneg _))
  have hf : update P z D W q a = a := H.fixed.symm
  change ‖update P z D W q a - _‖ ≤ _ at he
  rw [hf] at he
  change ‖a - b‖ ≤ _
  linarith [norm_sub_le_norm_sub_add_norm_sub a (update P z D W q b) b]

theorem continuous_result [CompleteSpace X] {z q : I → X} {D : I → X →L[ℝ] Y}
    {W : I → Y →L[ℝ] X} {e d : I → ℝ} {S : Set I}
    (h : ∀ i ∈ S, Available P (z i) (D i) (W i) (q i) K (d i) (e i))
    (hz : ContinuousOn z S) (hD : ContinuousOn D S) (hW : ContinuousOn W S)
    (hq : ContinuousOn q S) :
    ContinuousOn (fun i => result P (z i) (D i) (W i) (q i) K (e i)) S := by
  intro i hi
  let b := result P (z i) (D i) (W i) (q i) K (e i)
  have he : b = update P (z i) (D i) (W i) (q i) b := (h i hi).solved.fixed
  have hc : ContinuousOn (fun j => update P (z j) (D j) (W j) (q j) b) S :=
    hq.add (hW.clm_apply (((h i hi).bounds.smooth.continuous.comp_continuousOn
      (hz.add continuousOn_const)).sub (hD.clm_apply (continuousOn_const.sub hq))))
  have ht := (((hc i hi).sub (continuousWithinAt_const (b:=b))).norm.const_mul 2)
  change ContinuousWithinAt (fun j => 2 * ‖update P (z j) (D j) (W j) (q j) b - b‖) S i at ht
  have hh := ht.tendsto
  rw [← he,sub_self,norm_zero,mul_zero] at hh
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (Eventually.mono self_mem_nhdsWithin fun j hj =>
      (h j hj).distance (h i hi).small (h i hi).solved.size) hh

end Orlicz.Counter.Time
