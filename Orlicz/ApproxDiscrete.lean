import Orlicz.ApproxMeasure

/-! # Approximation by discrete measures on a compact metric space -/

noncomputable section
namespace Orlicz.Approx

open Set Filter Topology MeasureTheory

variable {S : Type*} [MetricSpace S] [CompactSpace S] [MeasurableSpace S] [BorelSpace S]

/-- Push forward by finite-valued measurable approximations of the identity. -/
def discrete (μ : Measure S) (i : ℕ) := μ.map (stronglyMeasurable_id.approx i)

instance finite_discrete (μ : Measure S) [IsFiniteMeasure μ] (i : ℕ) :
    IsFiniteMeasure (discrete μ i) :=
  Measure.isFiniteMeasure_map μ _

theorem finite_support_discrete (μ : Measure S) (i : ℕ) :
    ∃ T : Set S, T.Finite ∧ discrete μ i Tᶜ = 0 := by
  let g : SimpleFunc S S := stronglyMeasurable_id.approx i
  refine ⟨range g, g.finite_range, ?_⟩
  change μ.map g (range g)ᶜ = 0
  rw [Measure.map_apply g.measurable g.finite_range.measurableSet.compl]
  simp

theorem discrete_weak (μ : Measure S) [IsFiniteMeasure μ] (f : C(S, ℝ)) :
    Tendsto (fun i => ∫ x, f x ∂discrete μ i) atTop (𝓝 (∫ x, f x ∂μ)) := by
  let g : ℕ → SimpleFunc S S := stronglyMeasurable_id.approx
  have he (i : ℕ) : (∫ x, f x ∂discrete μ i) = ∫ x, f (g i x) ∂μ :=
    integral_map (g i).measurable.aemeasurable f.continuous.aestronglyMeasurable
  simp_rw [he]
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
    (fun i => (f.continuous.measurable.comp (g i).measurable).aestronglyMeasurable)
    (integrable_const _) (fun i => Eventually.of_forall fun x => f.norm_coe_le_norm _) ?_
  exact Eventually.of_forall fun x =>
    (f.continuous.tendsto x).comp (stronglyMeasurable_id.tendsto_approx x)

end Orlicz.Approx
