import Orlicz.ApproxCutoff

/-! # The primitive and the uniform estimates of Lemma 4.3 -/

noncomputable section
namespace Orlicz.Approx

open Filter Set MeasureTheory Topology

variable {ϕ : ℝ → ℝ} {a b s ε : ℝ}

theorem inv_integrable (hc : ContinuousOn (fun s => 1 / ϕ s) (Ici 0))
    (ha : 0 ≤ a) (hb : 0 ≤ b) : IntervalIntegrable (fun s => 1 / ϕ s) volume a b :=
  (hc.mono (show uIcc a b ⊆ Ici 0 from fun _ hx => (le_min ha hb).trans hx.1)).intervalIntegrable

theorem primitive_cont (hc : ContinuousOn (fun s => 1 / ϕ s) (Ici 0)) :
    ContinuousOn (primitive ϕ) (Ici 0) := by
  have hc' : Continuous (fun t : ℝ => 1 / ϕ (max t 0)) :=
    hc.comp_continuous (continuous_id.max continuous_const) (fun x => mem_Ici.mpr (le_max_right x 0))
  apply (intervalIntegral.continuous_primitive
    (μ := volume) (fun a b => hc'.intervalIntegrable a b) 0).continuousOn.congr
  intro s hs
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le (show 0 ≤ s from hs)]
  intro t ht
  simp [max_eq_left ht.1]

theorem primitive_add (hc : ContinuousOn (fun s => 1 / ϕ s) (Ici 0))
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    primitive ϕ a + (∫ t in a..b, 1 / ϕ t) = primitive ϕ b :=
  intervalIntegral.integral_add_adjacent_intervals
    (inv_integrable hc le_rfl ha) (inv_integrable hc ha hb)

theorem primitive_mono (hc : ContinuousOn (fun s => 1 / ϕ s) (Ici 0))
    (hp : ∀ s, 0 ≤ s → 0 ≤ ϕ s) : MonotoneOn (primitive ϕ) (Ici 0) := by
  intro a ha b hb hab
  rw [← primitive_add hc ha hb]
  exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg hab
    (fun s hs => one_div_nonneg.mpr (hp _ (le_trans ha hs.1))))

@[simp] theorem primitive_zero (ϕ : ℝ → ℝ) : primitive ϕ 0 = 0 := by simp [primitive]

theorem energy_cont (n : ℕ) (A : Assumption ϕ) (he : 0 < ε) :
    ContinuousOn (energy n ϕ ε) (Ici 0) :=
  (primitive_cont (perturbed_inv_cont n A he)).add continuousOn_const

theorem energy_mono (n : ℕ) (A : Assumption ϕ) (he : 0 < ε) :
    MonotoneOn (energy n ϕ ε) (Ici 0) := fun _ ha _ hb hab =>
  add_le_add_left (primitive_mono (perturbed_inv_cont n A he)
    (fun _ => perturbed_nonneg n A he) ha hb hab) _

@[simp] theorem energy_zero (n : ℕ) (ϕ : ℝ → ℝ) (ε : ℝ) :
    energy n ϕ ε 0 = primitive ϕ (2 * ε) := by simp [energy]

theorem energy_large (n : ℕ) (A : Assumption ϕ) (he : 0 < ε) (h : 2 * ε ≤ s) :
    energy n ϕ ε s = primitive ϕ s + primitive (perturbed n ϕ ε) (2 * ε) := by
  have e : 0 ≤ 2 * ε := by positivity
  have hi : (∫ t in (2 * ε)..s, 1 / perturbed n ϕ ε t) = ∫ t in (2 * ε)..s, 1 / ϕ t := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le h]
    intro t ht
    simp only [perturbed_large n ϕ he ht.1]
  unfold energy
  rw [← primitive_add (perturbed_inv_cont n A he) e (e.trans h), hi,
    ← primitive_add A.inv_cont e (e.trans h)]
  ring

theorem eq45 (n : ℕ) (A : Assumption ϕ) (he : 0 < ε) (hs : 0 ≤ s) :
    primitive ϕ s ≤ energy n ϕ ε s := by
  have e : 0 ≤ 2 * ε := by positivity
  rcases le_total s (2 * ε) with h | h
  · have h₁ := energy_mono n A he (mem_Ici.mpr le_rfl) hs hs
    rw [energy_zero] at h₁
    exact (primitive_mono A.inv_cont (fun _ => A.nonneg) hs e h).trans h₁
  rw [energy_large n A he h]
  exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg e
    (fun s hs => one_div_nonneg.mpr (perturbed_nonneg n A he hs.1)))

theorem energy_growth (n : ℕ) (A : Assumption ϕ) (he : 0 < ε) :
    Tendsto (energy n ϕ ε) atTop atTop :=
  tendsto_atTop_mono' _ (by filter_upwards [eventually_ge_atTop (0 : ℝ)]
                             with s hs using eq45 n A he hs) A.growth

/-- The estimate in (4.6) follows by splitting the integral at ε. -/
theorem cutoff_integral (n : ℕ) (A : Assumption ϕ) (he : 0 < ε) :
    primitive (perturbed n ϕ ε) (2 * ε) ≤
      (2 * ε) ^ ((n : ℝ) + 1 + ε) + primitive ϕ (2 * ε) - primitive ϕ ε := by
  have h : ε ≤ 2 * ε := by linarith
  have e := he.le.trans h
  have hc := perturbed_inv_cont n A he
  let C := (2 * ε) ^ ((n : ℝ) + ε)
  have hc₁ : primitive (perturbed n ϕ ε) ε ≤ ε * C := by
    have H := intervalIntegral.integral_mono_on he.le (inv_integrable hc le_rfl he.le)
      (intervalIntegrable_const (c := C)) (fun t ht => by
        rw [perturbed_inv_small n ϕ he ht.1 ht.2]
        exact Real.rpow_le_rpow ht.1 (ht.2.trans h) (by positivity))
    simpa [primitive, intervalIntegral.integral_const, smul_eq_mul] using H
  have hi := inv_integrable A.inv_cont he.le e
  have hc₂ := intervalIntegral.integral_mono_on h (inv_integrable hc he.le e)
    (hi.add (intervalIntegrable_const (c := C))) (fun t ht =>
      (eq44 n A he (he.le.trans ht.1)).trans
        (add_le_add_right (Real.rpow_le_rpow (he.le.trans ht.1) ht.2 (by positivity)) _))
  rw [intervalIntegral.integral_add hi intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul] at hc₂
  rw [show (n : ℝ) + 1 + ε = ((n : ℝ) + ε) + 1 by ring,
    Real.rpow_add_one (by positivity)]
  change _ ≤ C * (2 * ε) + _ - _
  linarith only [hc₁, hc₂, primitive_add hc he.le e, primitive_add A.inv_cont he.le e]

theorem eq46_large (n : ℕ) (A : Assumption ϕ) (he : 0 < ε) (hs : 2 * ε ≤ s) :
    energy n ϕ ε s - primitive ϕ s ≤
      (2 * ε) ^ ((n : ℝ) + 1 + ε) + primitive ϕ (2 * ε) - primitive ϕ ε := by
  rw [energy_large n A he hs, add_sub_cancel_left]
  exact cutoff_integral n A he

/-- For s below 2ε the integral cannot be replaced by its value at 2ε.
On this interval we integrate (4.4) only up to s. -/
theorem eq46_uniform (n : ℕ) (A : Assumption ϕ) (he : 0 < ε) (hs : 0 ≤ s) :
    energy n ϕ ε s - primitive ϕ s ≤
      (2 * ε) ^ ((n : ℝ) + 1 + ε) + primitive ϕ (2 * ε) := by
  rcases le_total (2 * ε) s with h | h
  · exact (eq46_large n A he h).trans (sub_le_self _
      (intervalIntegral.integral_nonneg he.le fun _ ht => one_div_nonneg.mpr (A.nonneg ht.1)))
  let C := (2 * ε) ^ ((n : ℝ) + ε)
  have hi := inv_integrable A.inv_cont le_rfl hs
  have hu := intervalIntegral.integral_mono_on hs
    (inv_integrable (perturbed_inv_cont n A he) le_rfl hs)
    (hi.add (intervalIntegrable_const (c := C))) (fun t ht =>
      (eq44 n A he ht.1).trans
        (add_le_add_right (Real.rpow_le_rpow ht.1 (ht.2.trans h) (by positivity)) _))
  rw [intervalIntegral.integral_add hi intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hu
  rw [show (n : ℝ) + 1 + ε = ((n : ℝ) + ε) + 1 by ring, Real.rpow_add_one (by positivity)]
  change primitive (perturbed n ϕ ε) s + _ - _ ≤ C * (2 * ε) + _
  change primitive (perturbed n ϕ ε) s ≤ primitive ϕ s + s * C at hu
  linarith only [hu, mul_le_mul_of_nonneg_right h (show 0 ≤ C by unfold C; positivity)]

end Orlicz.Approx
