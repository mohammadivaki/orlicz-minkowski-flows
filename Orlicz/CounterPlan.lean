import Orlicz.CounterAdvance
import Orlicz.CounterVolReflection

/-! # Stability for the nearby translates -/

noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff NNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical ChristoffelMinkowski.Short
open TauCeti TauCeti.ParabolicSpaceTime
open ParabolicCurvature.Analysis


namespace Orlicz.Counter.Time

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 750000

attribute [local instance] derivativesGroup derivativesSpace bilinearGroup bilinearSpace
  dualGroup dualSpace derivativesFinite

open ParabolicCurvature ParabolicCurvature.Evolution


open Chart
variable {α : ℝ≥0} {T : ℝ} {w : Ambient 2 → ℝ} {b : Space 2 α}

open Spectrum

theorem contracting_plan (hα : 0 < α) (hα₁ : α < 1) :
    ∃ (T : ℝ) (hT : 0 < T) (A : Plan α T), 1 < T ∧ 4 ≤ Real.exp (2*T) ∧
      ∀ᶠ p in 𝓝 (0:Parameter), ∀ b : Space 2 α, (∃ w, Represents b w) →
        Symmetric (Chart.value α b) → Chart.P α p.1 p.2 b = b →
          ‖trace (t₁ hT) (Time.linear (A.B p) (A.W p) (Static b))‖ ≤ ‖b‖/4 := by
  obtain ⟨T,hT,A,ht,hg,hs⟩ := Plan.select hα hα₁
  refine ⟨T,hT,A,ht,hg,?_⟩
  unfold Plan.Contracts at hs
  filter_upwards [hs] with p hp
  rintro b ⟨w,hw⟩ he hb
  refine hp _ ⟨w,hw⟩ ?_ hb
  obtain ⟨v,hv⟩ := projected_rep hα hα₁.le 0 0 hw
  have hh := (he.project hα hα₁ 0 0).stable hα hα₁ hv
    (Chart.P_idem hα hα₁.le small_zero (Chart.good_origin small_zero) b)
  rw [show ⇑(Chart.value α (Chart.P α 0 0 b)) = (fun x => v x.val) from funext (value_rep hv)]
  exact hh

end Orlicz.Counter.Time
