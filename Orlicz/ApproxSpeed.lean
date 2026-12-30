import Orlicz.ApproxLaw
import Orlicz.Dissipation

/-! # Passage from smooth speeds to continuous speeds in Section 4.3 -/

noncomputable section
namespace Orlicz.Approx

open Set Filter Topology MeasureTheory
open scoped ContDiff

variable {ϕ : ℝ → ℝ}

theorem perturbed_speed (n : ℕ) (A : Assumption ϕ) (P : Speed ϕ) {ε : ℝ} (he : 0 < ε) :
    Speed (perturbed n ϕ ε) := by
  have hw : ContDiff ℝ ∞ (cutoff ε) :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const ε)
  have hc : ContDiffOn ℝ ∞ (fun s : ℝ => s ^ (-(n : ℝ) - ε)) (Ioi 0) :=
    contDiffOn_id.rpow_const_of_ne (fun _ hs => ne_of_gt hs)
  have h : ContDiffOn ℝ ∞ (perturbed n ϕ ε) (Ioi 0) :=
    ((contDiffOn_const.sub hw.contDiffOn).mul hc).add (hw.contDiffOn.mul P.smooth)
  exact ⟨h, (perturbed_assumption n A he).pos⟩

theorem energy_deriv (n : ℕ) (A : Assumption ϕ) {ε s : ℝ} (he : 0 < ε) (hs : 0 < s) :
    HasDerivAt (energy n ϕ ε) (1 / perturbed n ϕ ε s) s :=
  ((perturbed_assumption n A he).law.deriv hs).add_const _

/-- Uniform error on a compact interval for the integrals starting at zero. -/
theorem primitive_convergence (A : Law ϕ) {p : ℕ → ℝ → ℝ} (hp : ∀ i, Law (p i))
    (ht : TendstoUniformlyOn (fun i s => 1 / p i s) (fun s => 1 / ϕ s) atTop (Ici 0))
    {b : ℝ} (hb : 0 < b) :
    TendstoUniformlyOn (fun i => primitive (p i)) (primitive ϕ) atTop (Icc 0 b) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro δ hδ
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht (δ / (2 * b)) (by positivity)]
    with i hi
  intro s hs
  rw [dist_eq_norm, primitive, primitive, ← intervalIntegral.integral_sub
    (A.int hs.1) ((hp i).int hs.1)]
  refine lt_of_le_of_lt (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := δ / (2 * b)) ?_) ?_
  · rw [uIoc_of_le hs.1]
    intro t ht
    simpa only [dist_eq_norm] using (hi t (mem_Ici.mpr ht.1.le)).le
  rw [sub_zero, abs_of_nonneg hs.1]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hs.2 (by positivity))
  rw [show δ / (2 * b) * b = δ / 2 by field_simp]
  exact half_lt_self hδ

theorem Law.approximation_aux (A : Law ϕ) :
    ∃ p : ℕ → ℝ → ℝ, (∀ i, Speed (p i) ∧ Law (p i)) ∧
      (∀ i, p i 0 = ϕ 0 ∧ ∀ s, 0 < s → ϕ s / 2 ≤ p i s) ∧
      TendstoUniformlyOn (fun i s => 1 / p i s) (fun s => 1 / ϕ s) atTop (Ici 0) ∧
      (∀ i s, 0 ≤ s → primitive ϕ s ≤ primitive (p i) s) ∧
      Tendsto (fun i => primitive (p i) 1) atTop (𝓝 (primitive ϕ 1)) := by
  let δ (i : ℕ) := 1 / ((i : ℝ) + 1)
  have hd (i : ℕ) : 0 < δ i := by unfold δ; positivity
  have ht : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose p hz hc hp he hm hl using fun i => A.smooth_approx (hd i)
  have hu : TendstoUniformlyOn (fun i s => 1 / p i s) (fun s => 1 / ϕ s) atTop (Ici 0) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [ht.eventually (gt_mem_nhds hε)] with i hi
    exact fun s hs => (he i s hs).trans_lt hi
  refine ⟨p, fun i => ⟨⟨hc i, (hp i).pos⟩, hp i⟩, fun i => ⟨hz i, hl i⟩, hu, hm, ?_⟩
  exact (primitive_convergence A hp hu zero_lt_one).tendsto_at ⟨zero_le_one, le_rfl⟩

theorem Law.approximation (A : Law ϕ) :
    ∃ p : ℕ → ℝ → ℝ, (∀ i, Speed (p i) ∧ Law (p i)) ∧
      TendstoUniformlyOn (fun i s => 1 / p i s) (fun s => 1 / ϕ s) atTop (Ici 0) ∧
      (∀ i s, 0 ≤ s → primitive ϕ s ≤ primitive (p i) s) ∧
      Tendsto (fun i => primitive (p i) 1) atTop (𝓝 (primitive ϕ 1)) := by
  obtain ⟨p, h, _, hu⟩ := A.approximation_aux
  exact ⟨p, h, hu⟩

theorem Assumption.approximation (A : Assumption ϕ) :
    ∃ p : ℕ → ℝ → ℝ, (∀ i, Speed (p i) ∧ Assumption (p i)) ∧
      TendstoUniformlyOn (fun i s => 1 / p i s) (fun s => 1 / ϕ s) atTop (Ici 0) ∧
      (∀ i s, 0 ≤ s → primitive ϕ s ≤ primitive (p i) s) ∧
      Tendsto (fun i => primitive (p i) 1) atTop (𝓝 (primitive ϕ 1)) := by
  obtain ⟨p, h, hb, hu⟩ := A.law.approximation_aux
  refine ⟨p, fun i => ⟨(h i).1, (hb i).1.trans A.zero,
    (h i).2.pos, (h i).2.cont, ?_, (h i).2.growth⟩, hu⟩
  apply tendsto_atTop_mono' _ _ (A.blow.atTop_mul_const (show 0 < (2 : ℝ)⁻¹ by positivity))
  simpa only [EventuallyLE, ← div_eq_mul_inv] using
    (show ∀ᶠ s in 𝓝[>] (0:ℝ), ϕ s / 2 ≤ p i s from
      (eventually_mem_nhdsWithin).mono (hb i).2)

variable {S : Type*} [MetricSpace S] [CompactSpace S] [MeasurableSpace S] [BorelSpace S]
  [Nonempty S]

theorem minGauge_eventually (A : Law ϕ) {p : ℕ → ℝ → ℝ} (hp : ∀ i, Law (p i))
    (hle : ∀ i s, 0 ≤ s → primitive ϕ s ≤ primitive (p i) s)
    (ht : Tendsto (fun i => primitive (p i) 1) atTop (𝓝 (primitive ϕ 1)))
    (μ : Measure S) [IsFiniteMeasure μ] (H : S → C(S, ℝ)) (hc : Continuous H)
    (hpos : ∀ v x, 0 ≤ H v x) (hm : ∀ v, 0 < μ {x | 0 < H v x}) :
    0 < minGauge (primitive ϕ) μ H ∧ ∀ᶠ i in atTop,
      minGauge (primitive ϕ) μ H / 2 ≤ minGauge (primitive (p i)) μ H := by
  have ha := minGauge_pos _ A.cont_primitive A.mono (by simp) A.growth μ H hc hpos hm
  obtain ⟨b, hb, hv⟩ := segment_gap _ A.cont_primitive μ H hc hpos (half_pos ha) (half_lt_self ha)
  refine ⟨ha, ?_⟩
  filter_upwards [(ht.const_mul (μ.real univ)).eventually (gt_mem_nhds hb)] with i hi
  refine le_ciInf fun v => gauge_lower_of_integral (hp i).cont_primitive (hp i).mono
    (H v).continuous (hpos v) (half_pos ha) (hi.trans_le ((hv v).trans ?_))
  exact integral_mono (scaled_integrable A.cont_primitive (H v).continuous (hpos v) (half_pos ha))
    (scaled_integrable (hp i).cont_primitive (H v).continuous (hpos v) (half_pos ha))
    (fun x => hle i _ (div_nonneg (hpos v x) (half_pos ha).le))

end Orlicz.Approx
