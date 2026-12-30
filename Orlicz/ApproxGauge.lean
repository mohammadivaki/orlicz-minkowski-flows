import Orlicz.ApproxMeasure

/-! # The Orlicz norm and (4.1) -/

noncomputable section
namespace Orlicz.Approx

open Set Filter MeasureTheory Topology

variable {S : Type*} [MeasurableSpace S]

def admissible (Φ : ℝ → ℝ) (μ : Measure S) (h : S → ℝ) : Set ℝ :=
  {r | 0 < r ∧ (∫ x, Φ (h x / r) ∂μ) ≤ μ.real univ * Φ 1}

/-- The defining inequality is multiplied by the mass of μ. -/
def gauge (Φ : ℝ → ℝ) (μ : Measure S) (h : S → ℝ) : ℝ :=
  sInf (admissible Φ μ h)

theorem admissible_bdd (Φ : ℝ → ℝ) (μ : Measure S) (h : S → ℝ) :
    BddBelow (admissible Φ μ h) :=
  ⟨0, fun _ hr => hr.1.le⟩

theorem gauge_le {Φ : ℝ → ℝ} {μ : Measure S} {h : S → ℝ} {r : ℝ}
    (hr : r ∈ admissible Φ μ h) : gauge Φ μ h ≤ r :=
  csInf_le (admissible_bdd _ _ _) hr

theorem gauge_nonneg (Φ : ℝ → ℝ) (μ : Measure S) (h : S → ℝ) : 0 ≤ gauge Φ μ h := by
  rcases (admissible Φ μ h).eq_empty_or_nonempty with he | hne
  · simp [gauge, he]
  exact le_csInf hne fun _ hr => hr.1.le

theorem gauge_homogeneous (Φ : ℝ → ℝ) (μ : Measure S) (h : S → ℝ) {c : ℝ} (hc : 0 < c) :
    gauge Φ μ (fun x => c * h x) = c * gauge Φ μ h := by
  have H (r : ℝ) : c * r ∈ admissible Φ μ (fun x => c * h x) ↔ r ∈ admissible Φ μ h := by
    simp only [admissible, mem_ofPred_eq, mul_pos_iff_of_pos_left hc,
      mul_div_mul_left _ _ hc.ne']
  have G (r : ℝ) : r ∈ admissible Φ μ (fun x => c * h x) ↔ r / c ∈ admissible Φ μ h := by
    simpa only [mul_div_cancel₀ _ hc.ne'] using H (r / c)
  rcases (admissible Φ μ h).eq_empty_or_nonempty with he | ⟨a, ha⟩
  · have he' : admissible Φ μ (fun x => c * h x) = ∅ := by
      ext r
      rw [G, he]
      simp
    simp [gauge, he', he]
  apply le_antisymm
  · rw [mul_comm, ← div_le_iff₀ hc]
    exact le_csInf ⟨a, ha⟩ fun r hr => (div_le_iff₀ hc).mpr (by
      rw [mul_comm]; exact gauge_le ((H r).mpr hr))
  apply le_csInf ⟨c * a, (H a).mpr ha⟩
  intro r hr
  rw [mul_comm]
  exact (le_div_iff₀ hc).mp (gauge_le ((G r).mp hr))

variable [MetricSpace S]

def minGauge (Φ : ℝ → ℝ) (μ : Measure S) (H : S → C(S, ℝ)) :=
  ⨅ v, gauge Φ μ (H v)

theorem minGauge_le (Φ : ℝ → ℝ) (μ : Measure S) (H : S → C(S, ℝ)) (v : S) :
    minGauge Φ μ H ≤ gauge Φ μ (H v) := by
  refine ciInf_le ⟨0, ?_⟩ v
  rintro _ ⟨w, rfl⟩
  exact gauge_nonneg _ _ _

variable [CompactSpace S] [BorelSpace S]
variable {Φ : ℝ → ℝ} {μ : Measure S} [IsFiniteMeasure μ]

theorem scaled_integrable (hcΦ : ContinuousOn Φ (Ici 0))
    {h : S → ℝ} (hc : Continuous h) (hp : ∀ x, 0 ≤ h x) {r : ℝ} (hr : 0 < r) :
    Integrable (fun x => Φ (h x / r)) μ :=
  integrable_cont μ (hcΦ.comp_continuous (hc.div_const r)
    (fun x => mem_Ici.mpr (div_nonneg (hp x) hr.le)))

theorem admissible_nonempty (hcΦ : ContinuousOn Φ (Ici 0))
    (hmΦ : MonotoneOn Φ (Ici 0)) {h : S → ℝ} (hc : Continuous h)
    (hp : ∀ x, 0 ≤ h x) : (admissible Φ μ h).Nonempty := by
  let f : C(S, ℝ) := ⟨h, hc⟩
  have h₀ : 0 < ‖f‖ + 1 := by positivity
  refine ⟨_, h₀, ?_⟩
  have h₁ := integral_mono (scaled_integrable (μ := μ) hcΦ hc hp h₀)
    (integrable_const (Φ 1)) (fun x => by
      apply hmΦ (mem_Ici.mpr (div_nonneg (hp x) h₀.le)) (mem_Ici.mpr zero_le_one)
      have h₂ : h x ≤ ‖f‖ := (le_abs_self (h x)).trans (f.norm_coe_le_norm x)
      exact (div_le_one h₀).mpr (by linarith))
  simpa only [integral_const, smul_eq_mul] using h₁

theorem gauge_mono (hcΦ : ContinuousOn Φ (Ici 0)) (hmΦ : MonotoneOn Φ (Ici 0))
    {h g : S → ℝ} (hc : Continuous h) (gc : Continuous g) (hp : ∀ x, 0 ≤ h x)
    (hle : ∀ x, h x ≤ g x) : gauge Φ μ h ≤ gauge Φ μ g := by
  have gp (x : S) := (hp x).trans (hle x)
  apply le_csInf (admissible_nonempty hcΦ hmΦ gc gp)
  rintro r ⟨hr, h⟩
  refine gauge_le ⟨hr, le_trans ?_ h⟩
  exact integral_mono (scaled_integrable hcΦ hc hp hr) (scaled_integrable hcΦ gc gp hr)
    (fun x => hmΦ (mem_Ici.mpr (div_nonneg (hp x) hr.le))
      (mem_Ici.mpr (div_nonneg (gp x) hr.le)) (div_le_div_of_nonneg_right (hle x) hr.le))

theorem gauge_lower_of_integral (hcΦ : ContinuousOn Φ (Ici 0))
    (hmΦ : MonotoneOn Φ (Ici 0)) {h : S → ℝ} (hc : Continuous h)
    (hp : ∀ x, 0 ≤ h x) {c : ℝ} (h₀ : 0 < c)
    (hb : μ.real univ * Φ 1 < ∫ x, Φ (h x / c) ∂μ) : c ≤ gauge Φ μ h := by
  apply le_csInf (admissible_nonempty hcΦ hmΦ hc hp)
  rintro r ⟨hr, ht⟩
  by_contra! hlt
  apply hb.not_ge
  refine le_trans ?_ ht
  exact integral_mono (scaled_integrable hcΦ hc hp h₀) (scaled_integrable hcΦ hc hp hr)
    (fun x => hmΦ (mem_Ici.mpr (div_nonneg (hp x) h₀.le))
      (mem_Ici.mpr (div_nonneg (hp x) hr.le)) (div_le_div_of_nonneg_left (hp x) hr hlt.le))

/-- The segment inclusion and conservation of the integral yield (4.11). -/
theorem eq411 (Φ : ℝ → ℝ) (hcΦ : ContinuousOn Φ (Ici 0)) (hmΦ : MonotoneOn Φ (Ici 0))
    (μ : Measure S) [IsFiniteMeasure μ] (H : S → C(S, ℝ)) (hp : ∀ v x, 0 ≤ H v x)
    (h : S → ℝ) (v : S) (R : ℝ) (hcont : Continuous h) (hr : 0 < R)
    (hseg : ∀ x, R * H v x ≤ h x)
    (he : (∫ x, Φ (h x) ∂μ) ≤ μ.real univ * Φ 1) : R * minGauge Φ μ H ≤ 1 := by
  calc
    _ ≤ R * gauge Φ μ (H v) := mul_le_mul_of_nonneg_left (minGauge_le _ _ _ v) hr.le
    _ = gauge Φ μ (fun x => R * H v x) := (gauge_homogeneous _ _ _ hr).symm
    _ ≤ gauge Φ μ h := gauge_mono hcΦ hmΦ (continuous_const.mul (H v).continuous)
      hcont (fun x => mul_nonneg hr.le (hp v x)) hseg
    _ ≤ 1 := gauge_le ⟨zero_lt_one, by simpa only [div_one] using he⟩

theorem radius_bound_of_energy (Φ : ℝ → ℝ) (hcΦ : ContinuousOn Φ (Ici 0))
    (hmΦ : MonotoneOn Φ (Ici 0)) (μ : Measure S) [IsFiniteMeasure μ] (H : S → C(S, ℝ))
    (hp : ∀ v x, 0 ≤ H v x) (hmin : 0 < minGauge Φ μ H)
    (h : S → ℝ) (v : S) (R : ℝ) (hcont : Continuous h) (hr : 0 < R)
    (hseg : ∀ x, R * H v x ≤ h x)
    (he : (∫ x, Φ (h x) ∂μ) ≤ μ.real univ * Φ 1) : R ≤ 1 / minGauge Φ μ H :=
  (le_div_iff₀ hmin).mpr (eq411 Φ hcΦ hmΦ μ H hp h v R hcont hr hseg he)

end Orlicz.Approx
