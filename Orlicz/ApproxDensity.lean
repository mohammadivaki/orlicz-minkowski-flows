import Orlicz.ApproxDiscrete
import Orlicz.ApproxAverage

/-! # The smooth positive measures in Theorems 2.6 and 2.7 -/

noncomputable section
namespace Orlicz.Approx

open Set Filter Topology MeasureTheory
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

variable {n : ℕ} (μ : Measure (Directions n)) [IsFiniteMeasure μ]

/-- At fixed radius, replacing the discrete measures by their weak limit
preserves the limit of the smoothed densities uniformly on the sphere. -/
theorem discrete_density_limit (r : ℝ) :
    TendstoUniformly (fun i => smoothDensity (discrete μ i) r) (smoothDensity μ r) atTop := by
  let F : C(Directions n × Directions n, ℝ) := ⟨_, kernel_cont r⟩
  apply Metric.tendstoUniformly_iff.mpr
  intro δ hδ
  filter_upwards [weak_uniform μ (discrete μ) (discrete_weak μ)
    (isCompact_range F.curry.continuous) hδ] with i hi
  intro x
  rw [dist_comm, smoothDensity, smoothDensity, dist_add_left, Real.dist_eq]
  exact hi (F.curry x) ⟨x, rfl⟩

/-- Smooth the discrete measures by shrinking bumps. -/
theorem discrete_mollified_weak {r : ℕ → ℝ} (hr : ∀ i, 0 < r i)
    (ht : Tendsto r atTop (𝓝 0)) (ψ : Profile n) :
    Tendsto (fun i => ∫ x, ψ x ∂mollified (discrete μ i) (r i)) atTop
      (𝓝 (∫ x, ψ x ∂μ)) :=
  mollified_weak μ (discrete μ) (discrete_weak μ) hr ht ψ

/-- To preserve a group action, take the limit of the discrete averages at
each fixed radius. The difference of the two sequences of integrals tends
to zero since the averaged tests converge uniformly. -/
theorem invariant_mollified_weak {r : ℕ → ℝ} (hr : ∀ i, 0 < r i)
    (ht : Tendsto r atTop (𝓝 0)) (ψ : Profile n) :
    Tendsto (fun i => ∫ x, ψ x ∂mollified μ (r i)) atTop (𝓝 (∫ x, ψ x ∂μ)) := by
  have hc := averaged_tendsto hr ht ψ
  have hK := hc.isCompact_insert_range
  have h₀ : Tendsto (fun i => (∫ x, ψ x ∂mollified μ (r i)) -
      ∫ x, ψ x ∂mollified (discrete μ i) (r i)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro δ hδ
    filter_upwards [weak_uniform μ (discrete μ) (discrete_weak μ) hK hδ] with i hi
    rw [mollified_integral μ (hr i), mollified_integral _ (hr i), add_sub_add_left_eq_sub,
      Real.dist_eq, sub_zero, abs_sub_comm]
    exact hi (averaged (r i) ψ) (mem_insert_of_mem _ ⟨i, rfl⟩)
  simpa only [sub_add_cancel, zero_add] using h₀.add (discrete_mollified_weak μ hr ht ψ)

/-- Integral convergence for positive smooth densities, with all prescribed
orthogonal symmetries. The maps need not generate a finite group. -/
theorem smooth_approximation (G : Symmetry n) (hG : Orthogonal G) (hm : MeasureInvariant G μ) :
    ∃ (f : ℕ → Profile n) (ν : ℕ → Measure (Directions n)),
      (∀ i, IsFiniteMeasure (ν i)) ∧ (∀ i, Datum (f i) (ν i) ∧ Invariant G (f i)) ∧
      (∀ ψ : Profile n, Tendsto (fun i => ∫ x, ψ x ∂ν i) atTop (𝓝 (∫ x, ψ x ∂μ))) := by
  let r (i : ℕ) := 1 / ((i : ℝ) + 1)
  have hr (i : ℕ) : 0 < r i := by unfold r; positivity
  refine ⟨fun i => approximation μ (r i) (hr i), fun i => mollified μ (r i),
    fun _ => inferInstance, fun i => ⟨approximation_datum μ _ (hr i),
      approximation_invariant μ _ (hr i) G hG hm⟩, ?_⟩
  exact invariant_mollified_weak μ hr tendsto_one_div_add_atTop_nhds_zero_nat

end Orlicz.Approx
