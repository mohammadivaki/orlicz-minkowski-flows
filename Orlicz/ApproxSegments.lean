import Orlicz.ApproxGauge

/-! # Segment norms, Lemma 4.4 and (4.12) -/

noncomputable section
namespace Orlicz.Approx

open Set Filter MeasureTheory Topology

variable {S : Type*} [MetricSpace S] [CompactSpace S] [MeasurableSpace S] [BorelSpace S]
  [Nonempty S]

/-- Positivity of the minimum in Lemma 4.4. The integral of each segment
support function is positive, uniformly in its direction by compactness. -/
theorem minGauge_pos (Φ : ℝ → ℝ) (hcΦ : ContinuousOn Φ (Ici 0))
    (hmΦ : MonotoneOn Φ (Ici 0)) (h0 : 0 ≤ Φ 0) (hg : Tendsto Φ atTop atTop)
    (μ : Measure S) [IsFiniteMeasure μ] (H : S → C(S, ℝ)) (hc : Continuous H)
    (hp : ∀ v x, 0 ≤ H v x) (hm : ∀ v, 0 < μ {x | 0 < H v x}) :
    0 < minGauge Φ μ H := by
  obtain ⟨m, hm₀, hm'⟩ := isCompact_univ.exists_forall_le'
    ((integral_cont μ).comp hc).continuousOn (a := 0) (by
      intro v _
      apply (integral_pos_iff_support_of_nonneg (hp v)
        (integrable_cont μ (H v).continuous)).mpr
      exact (hm v).trans_le (measure_mono fun x hx => (show 0 < H v x from hx).ne'))
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  have hsmall : Tendsto (fun c : ℝ => μ.real univ * c + c * (μ.real univ * Φ 1))
      (𝓝[>] 0) (𝓝 0) := by
    have H₀ : Tendsto (fun c : ℝ => c) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (H₀.const_mul (μ.real univ)).add (H₀.mul_const (μ.real univ * Φ 1))
  obtain ⟨c, hc₀, hcm⟩ := ((show ∀ᶠ c in 𝓝[>] (0:ℝ), 0 < c from self_mem_nhdsWithin).and
    (hsmall.eventually (gt_mem_nhds hm₀))).exists
  obtain ⟨R, hR, hR'⟩ := ((eventually_gt_atTop 0).and
    (tendsto_atTop.mp hg (M / c))).exists
  have hd := div_pos hc₀ hR
  apply lt_of_lt_of_le hd
  refine le_ciInf fun v => gauge_lower_of_integral hcΦ hmΦ (H v).continuous (hp v) hd ?_
  have hi := scaled_integrable (μ := μ) hcΦ (H v).continuous (hp v) hd
  have hbound : ∀ x, H v x ≤ c + c * Φ (H v x / (c / R)) := by
    intro x
    have hn := mem_Ici.mpr (div_nonneg (hp v x) hd.le)
    rcases le_total (H v x) c with h | h
    · exact h.trans (le_add_of_nonneg_right
        (mul_nonneg hc₀.le (h0.trans (hmΦ (mem_Ici.mpr le_rfl) hn hn))))
    have hb : R ≤ H v x / (c / R) := (le_div_iff₀ hd).mpr (by
      rw [mul_div_cancel₀ _ hR.ne']; exact h)
    have hu : H v x ≤ M := ((le_abs_self _).trans ((H v).norm_coe_le_norm x)).trans
      (hM v (mem_univ _))
    apply le_add_of_nonneg_of_le hc₀.le
    rw [mul_comm]
    exact hu.trans ((div_le_iff₀ hc₀).mp (hR'.trans (hmΦ (mem_Ici.mpr hR.le) hn hb)))
  have ht := integral_mono (integrable_cont μ (H v).continuous)
    ((integrable_const c).add (hi.const_mul c)) hbound
  simp only [Pi.add_apply] at ht
  rw [integral_add (integrable_const _) (hi.const_mul _), integral_const,
    smul_eq_mul, integral_const_mul] at ht
  have h₁ : μ.real univ * c + c * (μ.real univ * Φ 1) <
      μ.real univ * c + c * ∫ x, Φ (H v x / (c / R)) ∂μ :=
    hcm.trans_le ((hm' v (mem_univ v)).trans ht)
  exact lt_of_mul_lt_mul_left (lt_of_add_lt_add_left h₁) hc₀.le

/-- At scale c/2 the integral is strictly larger than its defining threshold.
Taking its minimum over the sphere implements the compactness argument
of Lemma 4.4 at the limiting direction. -/
theorem segment_gap (Φ : ℝ → ℝ) (hcΦ : ContinuousOn Φ (Ici 0))
    (μ : Measure S) [IsFiniteMeasure μ] (H : S → C(S, ℝ))
    (hc : Continuous H) (hp : ∀ v x, 0 ≤ H v x)
    {c : ℝ} (hc₀ : 0 < c) (hl : c < minGauge Φ μ H) :
    ∃ b, μ.real univ * Φ 1 < b ∧ ∀ v, b ≤ ∫ x, Φ (H v x / c) ∂μ := by
  let g : C(ℝ, ℝ) := ⟨fun t => extend Φ hcΦ (t / c),
    (extend Φ hcΦ).continuous.comp (continuous_id.div_const c)⟩
  let J := (fun f : C(S, ℝ) => ∫ x, f x ∂μ) ∘ g.comp ∘ H
  have hJ (v : S) : J v = ∫ x, Φ (H v x / c) ∂μ := by
    apply integral_congr_ae
    exact Eventually.of_forall fun x => extend_eq hcΦ (div_nonneg (hp v x) hc₀.le)
  have hcJ : Continuous J := (integral_cont μ).comp (g.continuous_postcomp.comp hc)
  obtain ⟨w, _, hw⟩ := isCompact_univ.exists_isMinOn univ_nonempty hcJ.continuousOn
  refine ⟨J w, ?_, fun v => (hw (mem_univ v)).trans_eq (hJ v)⟩
  rw [hJ]
  by_contra! h
  exact hl.not_ge ((minGauge_le Φ μ H w).trans (gauge_le ⟨hc₀, h⟩))

variable {ϕ : ℝ → ℝ}

theorem lemma44 (n : ℕ) (hn : 0 < n) (A : Assumption ϕ)
    (μ : Measure S) [IsFiniteMeasure μ] (H : S → C(S, ℝ)) (hc : Continuous H)
    (hp : ∀ v x, 0 ≤ H v x) (hm : ∀ v, 0 < μ {x | 0 < H v x}) :
    0 < minGauge (primitive ϕ) μ H ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      minGauge (primitive ϕ) μ H / 2 ≤ minGauge (energy n ϕ ε) μ H := by
  have hΦ := primitive_cont A.inv_cont
  have hpos := minGauge_pos _ hΦ (primitive_mono A.inv_cont fun _ => A.nonneg)
    (by simp) A.growth μ H hc hp hm
  obtain ⟨b, hb, hv⟩ := segment_gap _ hΦ μ H hc hp (half_pos hpos) (half_lt_self hpos)
  have h₁ := ((lemma43_energy n hn A).tendsto_at (mem_Ici.mpr zero_le_one)).const_mul
    (μ.real univ)
  refine ⟨hpos, ?_⟩
  filter_upwards [self_mem_nhdsWithin, h₁.eventually (gt_mem_nhds hb)] with ε he hε
  refine le_ciInf fun v => gauge_lower_of_integral (energy_cont n A he) (energy_mono n A he)
    (H v).continuous (hp v) (half_pos hpos) (hε.trans_le ((hv v).trans ?_))
  exact integral_mono (scaled_integrable hΦ (H v).continuous (hp v) (half_pos hpos))
    (scaled_integrable (energy_cont n A he) (H v).continuous (hp v) (half_pos hpos))
    (fun x => eq45 n A he (div_nonneg (hp v x) (half_pos hpos).le))

theorem radius_bound (n : ℕ) (hn : 0 < n) (A : Assumption ϕ)
    (μ : Measure S) [IsFiniteMeasure μ] (H : S → C(S, ℝ)) (hc : Continuous H)
    (hp : ∀ v x, 0 ≤ H v x) (hm : ∀ v, 0 < μ {x | 0 < H v x}) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (h : S → ℝ) (v : S) (R : ℝ), Continuous h →
      0 < R → (∀ x, R * H v x ≤ h x) →
      (∫ x, energy n ϕ ε (h x) ∂μ) ≤ μ.real univ * energy n ϕ ε 1 →
      R ≤ 2 / minGauge (primitive ϕ) μ H := by
  obtain ⟨hc₀, hh⟩ := lemma44 n hn A μ H hc hp hm
  filter_upwards [self_mem_nhdsWithin, hh] with ε he hε
  intro h v R hcont hr hseg hE
  have ht := eq411 _ (energy_cont n A he) (energy_mono n A he) μ H hp h v R hcont hr hseg hE
  apply (le_div_iff₀ hc₀).mpr
  linarith only [ht, mul_le_mul_of_nonneg_left hε hr.le]

/-- The uniform lower bound in (4.12) also applies to the symmetric segment. -/
theorem eq412 (Φ : ℝ → ℝ) (hcΦ : ContinuousOn Φ (Ici 0))
    (hmΦ : MonotoneOn Φ (Ici 0)) (h0 : 0 ≤ Φ 0) (hg : Tendsto Φ atTop atTop)
    (μ : Measure S) [IsFiniteMeasure μ] (H : S → C(S, ℝ)) (hc : Continuous H)
    (hp : ∀ v x, 0 ≤ H v x) (hm : ∀ v, 0 < μ {x | 0 < H v x})
    (ν : ℕ → Measure S) [∀ i, IsFiniteMeasure (ν i)]
    (hw : ∀ f : C(S, ℝ), Tendsto (fun i => ∫ x, f x ∂ν i) atTop (𝓝 (∫ x, f x ∂μ))) :
    0 < minGauge Φ μ H / 2 ∧ ∀ᶠ i in atTop, minGauge Φ μ H / 2 ≤ minGauge Φ (ν i) H := by
  have hpos := minGauge_pos Φ hcΦ hmΦ h0 hg μ H hc hp hm
  let c := minGauge Φ μ H / 2
  have hc₀ : 0 < c := half_pos hpos
  obtain ⟨b, hb, hv⟩ := segment_gap Φ hcΦ μ H hc hp hc₀ (half_lt_self hpos)
  let g : C(ℝ, ℝ) := ⟨fun t => extend Φ hcΦ (t / c),
    (extend Φ hcΦ).continuous.comp (continuous_id.div_const c)⟩
  have hG := isCompact_range (g.continuous_postcomp.comp hc)
  obtain ⟨a, ha, hab⟩ := exists_between hb
  have h₁ := (weak_mass μ ν hw).mul_const (Φ 1)
  refine ⟨hc₀, ?_⟩
  filter_upwards [h₁.eventually (gt_mem_nhds ha), weak_uniform μ ν hw hG (sub_pos.mpr hab)]
    with i hi hu
  refine le_ciInf fun v => gauge_lower_of_integral hcΦ hmΦ (H v).continuous (hp v) hc₀ ?_
  have he (σ : Measure S) : (∫ x, g.comp (H v) x ∂σ) = ∫ x, Φ (H v x / c) ∂σ :=
    integral_congr_ae (Eventually.of_forall fun x => extend_eq hcΦ (div_nonneg (hp v x) hc₀.le))
  have h₂ := hu (g.comp (H v)) ⟨v, rfl⟩
  rw [he, he] at h₂
  apply hi.trans
  change a < ∫ x, Φ (H v x / c) ∂ν i
  linarith only [hv v, (abs_lt.mp h₂).1]

end Orlicz.Approx
