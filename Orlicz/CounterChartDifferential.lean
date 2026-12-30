import Orlicz.CounterChartRead

/-! # The differential of the chart at a translate -/

noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff NNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical ChristoffelMinkowski.Short
open TauCeti TauCeti.ParabolicSpaceTime
open ParabolicCurvature.Analysis

namespace Orlicz.Counter.Time

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000

attribute [local instance] derivativesGroup derivativesSpace bilinearGroup bilinearSpace
  dualGroup dualSpace derivativesFinite

variable {α : ℝ≥0} {ε : ℝ} {p : ℝ × ℝ} {b : Space 2 α} {w : Ambient 2 → ℝ}

namespace Chart.Implicit

variable {δ : ℝ} {C : Implicit α δ}

theorem Valid.param_deriv (h : C.Valid ε p) (ha : 0 < α) (ha' : α ≤ 1) :
    HasFDerivAt (fun v => C.param (ε,v)) (center α ε p) (lift α ε p) := by
  let v := lift α ε p
  let q (b : Space 2 α) := C.param (ε,b)
  have he : q v = p := h.2
  have hd : DifferentiableAt ℝ q v := (h.1.1.differentiableAt (by decide)).comp v
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) ε v).differentiableAt
  have hg : Good ε (q v) := h.1.2.1
  have hh := apply_zero (((center_at α hg).differentiableAt (by simp)).comp v hd)
    (((lift_deriv α ε (q v)).comp v hd.hasFDerivAt).sub (hasFDerivAt_id (𝕜:=ℝ) v))
    (by change lift α ε (q v) - v = 0; rw [he]; exact sub_self _)
  have hz : (fun t => center α ε (q t) (lift α ε (q t) - t)) =ᶠ[𝓝 v] (fun _ => 0) :=
    ((continuous_const.prodMk continuous_id).tendsto (f:=fun t => (ε,t)) v).eventually h.1.2.2
  have hu := hh.unique ((hasFDerivAt_const (𝕜:=ℝ) (0:ℝ × ℝ) v).congr_of_eventuallyEq hz)
  refine hd.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun b => ?_)
  have hk := congrArg (fun L : Space 2 α →L[ℝ] ℝ × ℝ => L b) hu
  change center α ε (q v) (dirs α (q v) (fderiv ℝ q v b) - b) = 0 at hk
  rw [he,map_sub,center_dirs ha ha' h.good] at hk
  exact sub_eq_zero.mp hk

theorem Valid.read_deriv (h : C.Valid ε p) (ha : 0 < α) (ha' : α ≤ 1) (hε : Small ε) :
    HasFDerivAt (C.read ε) (tangent α ε p) (lift α ε p) := by
  let v := lift α ε p
  let q (b : Space 2 α) := C.param (ε,b)
  have he : q v = p := h.2
  have hg : Good ε (q v) := h.1.2.1
  have hd : HasFDerivAt q (center α ε p) v := h.param_deriv ha ha'
  have hu := (hasFDerivAt_id (𝕜:=ℝ) v).sub ((lift_deriv α ε (q v)).comp v hd)
  have hz : id v - (lift α ε ∘ q) v = 0 := by
    rw [Function.comp_apply,he]
    exact sub_self _
  have hs : ContDiffAt ℝ ∞ (positive α ε) (q v) :=
    (positive_smooth α hg.mass_ne).comp (f:=fun w => (ε,w)) (q v)
      (contDiffAt_const.prodMk contDiffAt_id)
  have ht : ContDiffAt ℝ ∞ (P α ε) (q v) :=
    (P_smooth α hg).comp (f:=fun w => (ε,w)) (q v)
      (contDiffAt_const.prodMk contDiffAt_id)
  have hh := apply_zero ((hs.differentiableAt (by simp)).comp v hd.differentiableAt) hu hz
  have hk := apply_zero ((ht.differentiableAt (by simp)).comp v hd.differentiableAt) hu hz
  refine (hd.prodMk (hh.prodMk hk)).congr_fderiv (ContinuousLinearMap.ext fun b => ?_)
  change (center α ε p b,positive α ε (q v) (b - dirs α (q v) (center α ε p b)),
    P α ε (q v) (b - dirs α (q v) (center α ε p b))) = tangent α ε p b
  rw [he,map_sub,map_sub,positive_dirs ha ha' hε,P_dirs ha ha' hε h.good,
    sub_zero,sub_zero,tangent_apply]

theorem Valid.chart_deriv (h : C.Valid ε p) (ha : 0 < α) (ha' : α ≤ 1) (hε : Small ε) :
    HasFDerivAt (C.chart ε p) (tangent α ε p) 0 := by
  have hh : HasFDerivAt (C.read ε) (tangent α ε p) (lift α ε p + 0) := by
    rw [add_zero]
    exact h.read_deriv ha ha' hε
  unfold chart
  have he := hh.comp (f:=fun v => lift α ε p + v) (0:Space 2 α) ((hasFDerivAt_id (𝕜:=ℝ) (0:Space 2 α)).const_add (lift α ε p))
  exact he.congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)

end Chart.Implicit

end Orlicz.Counter.Time
