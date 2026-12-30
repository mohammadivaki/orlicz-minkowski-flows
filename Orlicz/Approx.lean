import Orlicz.ApproxSegments

/-! # Uniform bounds for the denominators in Lemma 4.5 -/

noncomputable section
namespace Orlicz.Approx

open Set Filter MeasureTheory Topology

variable {ϕ : ℝ → ℝ} {S : Type*} [MetricSpace S] [CompactSpace S]
  [MeasurableSpace S] [BorelSpace S]

theorem ratio_cont (A : Assumption ϕ) :
    ContinuousOn (fun s => s / ϕ s) (Ici 0) := by
  simpa only [Pi.mul_def, id_eq, mul_one_div] using continuousOn_id.mul A.inv_cont

theorem perturbed_ratio_cont (n : ℕ) (A : Assumption ϕ) {ε : ℝ} (he : 0 < ε) :
    ContinuousOn (fun s => s / perturbed n ϕ ε s) (Ici 0) := by
  simpa only [Pi.mul_def, id_eq, mul_one_div] using continuousOn_id.mul (perturbed_inv_cont n A he)

theorem compact_integrals (μ : Measure S) [IsFiniteMeasure μ]
    (K : Set C(S, ℝ)) (hK : IsCompact K) (hp : ∀ h ∈ K, ∀ x, 0 ≤ h x)
    (hm : ∀ h ∈ K, 0 < μ {x | 0 < h x}) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ h ∈ K, (∫ x, h x ∂μ) ∈ Icc a b := by
  have hc := (integral_cont μ).continuousOn (s := K)
  obtain ⟨a, ha, hal⟩ := hK.exists_forall_le' hc (a := 0) (by
    intro h hh
    apply (integral_pos_iff_support_of_nonneg (hp h hh)
      (integrable_cont μ h.continuous)).mpr
    exact (hm h hh).trans_le (measure_mono fun x hx => (show 0 < h x from hx).ne'))
  obtain ⟨b, hb⟩ := hK.bddAbove_image hc
  exact ⟨a, max a b, ha, ha.trans_le (le_max_left _ _), fun h hh =>
    ⟨hal h hh, (hb ⟨h, hh, rfl⟩).trans (le_max_right _ _)⟩⟩

/-- The compact set consists of support functions. The geometric inputs are
Blaschke selection and positivity of the mass of each open hemisphere. -/
theorem lemma45 (n : ℕ) (hn : 0 < n) (A : Assumption ϕ)
    (μ : Measure S) [IsFiniteMeasure μ]
    (K : Set C(S, ℝ)) (hK : IsCompact K) (hp : ∀ h ∈ K, ∀ x, 0 ≤ h x)
    (hm : ∀ h ∈ K, 0 < μ {x | 0 < h x}) :
    ∃ l L : ℝ, 0 < l ∧ 0 < L ∧ ∀ (ν : ℕ → Measure S) [∀ i, IsFiniteMeasure (ν i)],
    (∀ f : C(S, ℝ), Tendsto (fun i => ∫ x, f x ∂ν i) atTop (𝓝 (∫ x, f x ∂μ))) →
    ∃ N : ℕ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i ≥ N, ∀ h ∈ K,
      (∫ x, h x / ϕ (h x) ∂ν i) ∈ Icc l L ∧
      (∫ x, h x / perturbed n ϕ ε (h x) ∂ν i) ∈ Icc l L := by
  let g := extend _ (ratio_cont A)
  have he (h : C(S, ℝ)) (hh : h ∈ K) (x : S) :
      g.comp h x = h x / ϕ (h x) := extend_eq (ratio_cont A) (hp h hh x)
  have hG := hK.image g.continuous_postcomp
  obtain ⟨a, b, ha, hb, hab⟩ := compact_integrals μ _ hG (by
    rintro _ ⟨h, hh, rfl⟩ x
    rw [he h hh]
    exact div_nonneg (hp h hh x) (A.nonneg (hp h hh x))) (by
    rintro _ ⟨h, hh, rfl⟩
    apply (hm h hh).trans_le (measure_mono ?_)
    intro x hx
    change 0 < h x at hx
    change 0 < g.comp h x
    rw [he h hh]
    exact div_pos hx (A.pos _ hx))
  refine ⟨a / 2, b + a, by positivity, by positivity, ?_⟩
  intro ν _ hw
  let M := μ.real univ + 1
  have hM : 0 < M := add_pos_of_nonneg_of_pos measureReal_nonneg zero_lt_one
  have hν := (weak_mass μ ν hw).eventually (gt_mem_nhds
    (show μ.real univ < M from lt_add_one _))
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hν.and (weak_uniform μ ν hw hG (show 0 < a / 4 by positivity)))
  let δ := (a / 4) / M
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨N, ?_⟩
  filter_upwards [self_mem_nhdsWithin, Metric.tendstoUniformlyOn_iff.mp
    (lemma43_ratio n hn A) δ hd] with ε hε hδ
  intro i hi h hh
  have hg : g.comp h ∈ g.comp '' K := ⟨h, hh, rfl⟩
  have hh₁ := hab _ hg
  have hh₂ := (hN i hi).2 _ hg
  simp only [he h hh] at hh₁ hh₂
  have hi₁ := integrable_cont (ν i)
    ((ratio_cont A).comp_continuous h.continuous (fun x => mem_Ici.mpr (hp h hh x)))
  have hi₂ := integrable_cont (ν i)
    ((perturbed_ratio_cont n A hε).comp_continuous h.continuous
      (fun x => mem_Ici.mpr (hp h hh x)))
  have hh₃ : |(∫ x, h x / ϕ (h x) ∂ν i) -
      ∫ x, h x / perturbed n ϕ ε (h x) ∂ν i| ≤ a / 4 := by
    simp only [Function.comp_def] at hi₁ hi₂
    rw [← Real.norm_eq_abs, ← integral_sub hi₁ hi₂]
    apply le_trans (norm_integral_le_of_norm_le_const (C := δ) ?_)
    · exact (mul_le_mul_of_nonneg_left (hN i hi).1.le hd.le).trans_eq
        (div_mul_cancel₀ _ hM.ne')
    refine Eventually.of_forall fun x => ?_
    simpa only [Function.comp_apply, ← dist_eq_norm] using
      (hδ (h x) (mem_Ici.mpr (hp h hh x))).le
  obtain ⟨hl, hu⟩ := hh₁
  obtain ⟨hl', hu'⟩ := abs_lt.mp hh₂
  obtain ⟨hl'', hu''⟩ := abs_le.mp hh₃
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

theorem lemma45_fixed (n : ℕ) (hn : 0 < n) (A : Assumption ϕ)
    (μ : Measure S) [IsFiniteMeasure μ]
    (K : Set C(S, ℝ)) (hK : IsCompact K) (hp : ∀ h ∈ K, ∀ x, 0 ≤ h x)
    (hm : ∀ h ∈ K, 0 < μ {x | 0 < h x}) :
    ∃ l L : ℝ, 0 < l ∧ 0 < L ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ h ∈ K,
      (∫ x, h x / perturbed n ϕ ε (h x) ∂μ) ∈ Icc l L := by
  obtain ⟨l, L, hl, hL, h⟩ := lemma45 n hn A μ K hK hp hm
  obtain ⟨N, hN⟩ := h (fun _ => μ) (fun _ => tendsto_const_nhds)
  exact ⟨l, L, hl, hL, hN.mono fun _ hε h hh => (hε N le_rfl h hh).2⟩

end Orlicz.Approx
