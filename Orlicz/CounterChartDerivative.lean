import Orlicz.CounterChartBase

/-! # The translation differential -/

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

namespace Chart

def dirs (α : ℝ≥0) (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] Space 2 α :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (dir α p 0) +
  (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (dir α p 1)

theorem dirs_apply (α : ℝ≥0) (p q : ℝ × ℝ) :
    dirs α p q = q.1 • dir α p 0 + q.2 • dir α p 1 := rfl

theorem dirs_smooth (α : ℝ≥0) : ContDiff ℝ ∞ (dirs α) := by
  let L := ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ℝ × ℝ) (Space 2 α)
  exact (((L (ContinuousLinearMap.fst ℝ ℝ ℝ)).contDiff).comp (dir_smooth α 0)).add
    (((L (ContinuousLinearMap.snd ℝ ℝ ℝ)).contDiff).comp (dir_smooth α 1))

theorem lift_deriv (α : ℝ≥0) (ε : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (lift α ε) (dirs α p) p := by
  have hx := hasFDerivAt_fst (𝕜 := ℝ) (p := p)
  have hy := hasFDerivAt_snd (𝕜 := ℝ) (p := p)
  have hd := ((hx.const_add R).smul
    ((hy.cos.smul_const (axis α 0)).add (hy.sin.smul_const (axis α 1)))).const_add
        (jetOf α (fun _ => 1) + ε • jetOf α cubic)
  refine hd.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro q
  rw [dirs_apply]
  simp [dir]
  module

end Chart

end Orlicz.Counter.Time
