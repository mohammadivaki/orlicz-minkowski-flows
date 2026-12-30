import Orlicz.ApproxBump

/-! # Integration of the smooth densities against continuous functions -/

noncomputable section
namespace Orlicz.Approx

open Set Filter Topology MeasureTheory
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

variable {n : ℕ}

theorem averaged_cont (r : ℝ) (ψ : Profile n) :
    Continuous (fun y : Directions n => ∫ x, kernel r x y * ψ x ∂area n) := by
  let F : C(Directions n × Directions n, ℝ) := ⟨fun p => kernel r p.2 p.1 * ψ p.2,
    ((kernel_cont r).comp (continuous_snd.prodMk continuous_fst)).mul
      (ψ.continuous.comp continuous_snd)⟩
  exact (integral_cont (area n)).comp F.curry.continuous

def averaged (r : ℝ) (ψ : Profile n) : Profile n :=
  ⟨_, averaged_cont r ψ⟩

set_option maxHeartbeats 600000 in
theorem averaged_estimate {r : ℝ} (hr : 0 < r) (ψ : Profile n)
    (y : Directions n) {δ : ℝ}
    (h : ∀ x, dist x y < r → dist (ψ x) (ψ y) < δ) :
    dist (averaged r ψ y) (ψ y) ≤ δ := by
  have hc : Continuous (fun x => kernel r x y) :=
    (bump_cont r y).div_const (mass r y)
  have hi : Integrable (fun x => kernel r x y * ψ x) (area n) := cint (hc.mul ψ.continuous)
  have hc' (c : ℝ) : Integrable (fun x => kernel r x y * c) (area n) :=
    cint (hc.mul continuous_const)
  have he : averaged r ψ y - ψ y = ∫ x, kernel r x y * (ψ x - ψ y) ∂area n := by
    change (∫ x, kernel r x y * ψ x ∂area n) - _ = _
    simp_rw [mul_sub]
    rw [integral_sub hi (hc' (ψ y)),
      integral_mul_const, kernel_mass, one_mul]
  rw [dist_eq_norm, he]
  calc
    _ ≤ ∫ x, ‖kernel r x y * (ψ x - ψ y)‖ ∂area n := norm_integral_le_integral_norm _
    _ ≤ ∫ x, kernel r x y * δ ∂area n := by
      have hi' : Integrable (fun x => kernel r x y * (ψ x - ψ y)) (area n) :=
        cint (hc.mul (ψ.continuous.sub continuous_const))
      apply integral_mono hi'.norm (hc' δ)
      intro x
      dsimp only
      rw [norm_mul, Real.norm_of_nonneg (kernel_nonneg r x y), ← dist_eq_norm]
      rcases lt_or_ge (dist x y) r with hx | hx
      · exact mul_le_mul_of_nonneg_left (h x hx).le (kernel_nonneg r x y)
      have hk : kernel r x y = 0 := by rw [kernel, bump_zero hr hx, zero_div]
      rw [hk, zero_mul, zero_mul]
    _ = δ := by rw [integral_mul_const, kernel_mass, one_mul]

theorem averaged_tendsto {r : ℕ → ℝ} (hr : ∀ i, 0 < r i)
    (ht : Tendsto r atTop (𝓝 0)) (ψ : Profile n) :
    Tendsto (fun i => averaged (r i) ψ) atTop (𝓝 ψ) := by
  apply ContinuousMap.tendsto_iff_tendstoUniformly.mpr
  apply Metric.tendstoUniformly_iff.mpr
  intro δ hδ
  obtain ⟨a, ha, hu⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous ψ.continuous) _ (half_pos hδ)
  filter_upwards [ht.eventually (gt_mem_nhds ha)] with i hi
  intro y
  rw [dist_comm]
  exact (averaged_estimate (hr i) ψ y fun _ hx =>
    hu (hx.trans hi)).trans_lt (half_lt_self hδ)

theorem mollified_integral (μ : Measure (Directions n)) [IsFiniteMeasure μ]
    {r : ℝ} (hr : 0 < r) (ψ : Profile n) :
    (∫ x, ψ x ∂mollified μ r) =
      r * (∫ x, ψ x ∂area n) + ∫ y, averaged r ψ y ∂μ := by
  have he := (approximation_datum μ r hr).integrate ψ
  simp only [approximation, ContinuousMap.coe_mk, one_div, inv_inv] at he
  rw [he]
  have hi : Continuous (fun x => ∫ y, kernel r x y ∂μ) := by
    let F : C(Directions n × Directions n, ℝ) := ⟨_, kernel_cont r⟩
    exact (integral_cont μ).comp F.curry.continuous
  unfold smoothDensity
  simp_rw [add_mul]
  have ht₁ : Integrable (fun x => r * ψ x) (area n) := cint (continuous_const.mul ψ.continuous)
  have ht₂ : Integrable (fun x => (∫ y, kernel r x y ∂μ) * ψ x) (area n) :=
    cint (hi.mul ψ.continuous)
  rw [integral_add ht₁ ht₂,
    integral_const_mul]
  congr 1
  simp_rw [← integral_mul_const]
  exact integral_integral_swap (cint ((kernel_cont r).mul (ψ.continuous.comp continuous_fst)))

/-- The convergence remains valid when the centers are distributed according to
any weakly convergent sequence of finite measures. -/
theorem mollified_weak (μ : Measure (Directions n)) [IsFiniteMeasure μ]
    (ν : ℕ → Measure (Directions n)) [∀ i, IsFiniteMeasure (ν i)]
    (hw : ∀ f : Profile n, Tendsto (fun i => ∫ x, f x ∂ν i) atTop (𝓝 (∫ x, f x ∂μ)))
    {r : ℕ → ℝ} (hr : ∀ i, 0 < r i) (ht : Tendsto r atTop (𝓝 0)) (ψ : Profile n) :
    Tendsto (fun i => ∫ x, ψ x ∂mollified (ν i) (r i)) atTop (𝓝 (∫ x, ψ x ∂μ)) := by
  simp_rw [fun i => mollified_integral (ν i) (hr i) ψ]
  simpa only [zero_mul, zero_add] using
    (ht.mul_const (∫ x, ψ x ∂area n)).add (weak_integral μ ν hw (averaged_tendsto hr ht ψ))

end Orlicz.Approx
