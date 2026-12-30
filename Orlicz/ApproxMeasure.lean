import Orlicz.ApproxUniform

/-! # Definition 4.1 and weak convergence with varying test functions -/

noncomputable section
namespace Orlicz.Approx

open Filter Set MeasureTheory Topology

variable {S : Type*} [MetricSpace S] [CompactSpace S]

/-- Hausdorff distance in support function coordinates. -/
def hausdorff (h g : C(S, ℝ)) := dist h g

theorem hausdorff_eq (h g : C(S, ℝ)) : hausdorff h g = ⨆ x, |h x - g x| := by
  simp only [hausdorff, ContinuousMap.dist_eq_iSup, Real.dist_eq]

theorem hausdorff_tendsto (h : ℕ → C(S, ℝ)) (g : C(S, ℝ)) :
    Tendsto (fun i => hausdorff (h i) g) atTop (𝓝 0) ↔ Tendsto h atTop (𝓝 g) :=
  tendsto_iff_dist_tendsto_zero.symm

/-- Here the pairing is restricted to the unit sphere. -/
def hatMap (pair : S → C(S, ℝ)) (v : S) : C(S, ℝ) :=
  ⟨fun u => max 0 (pair v u), continuous_const.max (pair v).continuous⟩

omit [CompactSpace S] in
theorem hatMap_nonneg (pair : S → C(S, ℝ)) (v u : S) : 0 ≤ hatMap pair v u :=
  le_max_left _ _

theorem hatMap_cont {pair : S → C(S, ℝ)} (hp : Continuous pair) : Continuous (hatMap pair) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_const.max (continuous_eval.comp
    ((hp.comp continuous_fst).prodMk continuous_snd))

/-- Extend a function on the half-line before composing with support functions. -/
def extend (g : ℝ → ℝ) (hg : ContinuousOn g (Ici 0)) : C(ℝ, ℝ) :=
  ⟨fun t => g (max t 0), hg.comp_continuous (continuous_id.max continuous_const)
    (fun t => mem_Ici.mpr (le_max_right t 0))⟩

theorem extend_eq {g : ℝ → ℝ} (hg : ContinuousOn g (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    extend g hg t = g t := congrArg g (max_eq_left ht)

variable [MeasurableSpace S] [BorelSpace S]

/-- The measure in Definition 4.1 (4). -/
def density (θ : Measure S) (f : S → ℝ) : Measure S :=
  θ.withDensity fun x => ENNReal.ofReal (1 / f x)

theorem integrable_cont (μ : Measure S) [IsFiniteMeasure μ] {f : S → ℝ}
    (hc : Continuous f) : Integrable f μ :=
  hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem integral_error (μ : Measure S) [IsFiniteMeasure μ] (f g : C(S, ℝ)) :
    ‖(∫ x, f x ∂μ) - ∫ x, g x ∂μ‖ ≤ ‖f - g‖ * μ.real univ := by
  rw [← integral_sub (integrable_cont μ f.continuous) (integrable_cont μ g.continuous)]
  exact norm_integral_le_of_norm_le_const
    (Eventually.of_forall fun x => (f - g).norm_coe_le_norm x)

omit [CompactSpace S] [BorelSpace S] in
theorem weak_mass (μ : Measure S) [IsFiniteMeasure μ]
    (ν : ℕ → Measure S) [∀ i, IsFiniteMeasure (ν i)]
    (hw : ∀ f : C(S, ℝ), Tendsto (fun i => ∫ x, f x ∂ν i) atTop (𝓝 (∫ x, f x ∂μ))) :
    Tendsto (fun i => (ν i).real univ) atTop (𝓝 (μ.real univ)) := by
  simpa [integral_const, smul_eq_mul] using hw (1 : C(S, ℝ))

/-- Split the integral into the change of integrand and the change of measure. -/
theorem weak_integral (μ : Measure S) [IsFiniteMeasure μ]
    (ν : ℕ → Measure S) [∀ i, IsFiniteMeasure (ν i)]
    (hw : ∀ f : C(S, ℝ), Tendsto (fun i => ∫ x, f x ∂ν i) atTop (𝓝 (∫ x, f x ∂μ)))
    {F : ℕ → C(S, ℝ)} {f : C(S, ℝ)} (hf : Tendsto F atTop (𝓝 f)) :
    Tendsto (fun i => ∫ x, F i x ∂ν i) atTop (𝓝 (∫ x, f x ∂μ)) := by
  have h : Tendsto (fun i => (∫ x, F i x ∂ν i) - ∫ x, f x ∂ν i) atTop (𝓝 0) :=
    squeeze_zero_norm (fun i => integral_error (ν i) (F i) f) (by
      simpa only [zero_mul] using
        (tendsto_iff_norm_sub_tendsto_zero.mp hf).mul (weak_mass μ ν hw))
  simpa only [sub_add_cancel, zero_add] using h.add (hw f)

theorem integral_cont (μ : Measure S) [IsFiniteMeasure μ] :
    Continuous (fun f : C(S, ℝ) => ∫ x, f x ∂μ) := by
  apply continuous_iff_seqContinuous.mpr
  intro F f hf
  exact weak_integral μ (fun _ => μ) (fun _ => tendsto_const_nhds) hf

/-- Compactness replaces a sequence of varying test functions by a convergent
subsequence, as in the contradiction argument in Lemma 4.5. -/
theorem weak_uniform (μ : Measure S) [IsFiniteMeasure μ]
    (ν : ℕ → Measure S) [∀ i, IsFiniteMeasure (ν i)]
    (hw : ∀ f : C(S, ℝ), Tendsto (fun i => ∫ x, f x ∂ν i) atTop (𝓝 (∫ x, f x ∂μ)))
    {K : Set C(S, ℝ)} (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in atTop, ∀ f ∈ K, |(∫ x, f x ∂ν i) - ∫ x, f x ∂μ| < δ := by
  rw [eventually_atTop]
  by_contra! h
  choose i hi F hF hδF using h
  obtain ⟨f, _, j, hj, hjF⟩ := hK.tendsto_subseq hF
  have hj' : Tendsto (i ∘ j) atTop atTop :=
    (tendsto_atTop_mono hi tendsto_id).comp hj.tendsto_atTop
  have h₁ := weak_integral μ (fun k => ν (i (j k))) (fun g => (hw g).comp hj') hjF
  have h₂ := (integral_cont μ).continuousAt.tendsto.comp hjF
  have h₃ := (h₁.sub h₂).abs
  rw [sub_self, abs_zero] at h₃
  obtain ⟨k, hk⟩ := (h₃.eventually (gt_mem_nhds hδ)).exists
  exact (hδF (j k)).not_gt hk

end Orlicz.Approx
