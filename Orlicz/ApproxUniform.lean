import Orlicz.ApproxEnergy

/-! # Lemma 4.3 on the full half-line -/

noncomputable section
namespace Orlicz.Approx

open Filter Set MeasureTheory Topology

variable {ϕ : ℝ → ℝ} {ε s : ℝ}

theorem eq47 (n : ℕ) (A : Assumption ϕ) (he : 0 < ε) (hs : 0 ≤ s) :
    |1 / ϕ s - 1 / perturbed n ϕ ε s| ≤ s ^ ((n : ℝ) + ε) + 2 / ϕ s := by
  have hp := Real.rpow_nonneg hs ((n : ℝ) + ε)
  have hc := one_div_nonneg.mpr (perturbed_nonneg n A he hs)
  have hf := one_div_nonneg.mpr (A.nonneg hs)
  rw [show 2 / ϕ s = 2 * (1 / ϕ s) by ring]
  exact abs_le.mpr ⟨by linarith [eq44 n A he hs], by linarith⟩

theorem eq48 (n : ℕ) (A : Assumption ϕ) (he : 0 < ε) (hs : 0 ≤ s) :
    |s / ϕ s - s / perturbed n ϕ ε s| ≤ s * (s ^ ((n : ℝ) + ε) + 2 / ϕ s) := by
  rw [show s / ϕ s - s / perturbed n ϕ ε s =
      s * (1 / ϕ s - 1 / perturbed n ϕ ε s) by ring, abs_mul, abs_of_nonneg hs]
  exact mul_le_mul_of_nonneg_left (eq47 n A he hs) hs

private theorem power_le_self {p s : ℝ} (hs : 0 ≤ s) (h : s ≤ 1) (hp : 1 ≤ p) :
    s ^ p ≤ s := by
  rcases hs.eq_or_lt with rfl | h₀
  · rw [Real.zero_rpow (by linarith)]
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge h₀ h hp

theorem lemma43_energy (n : ℕ) (hn : 0 < n) (A : Assumption ϕ) :
    TendstoUniformlyOn (energy n ϕ) (primitive ϕ) (𝓝[>] 0) (Ici 0) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro δ hδ
  obtain ⟨r, hr, h⟩ := Metric.continuousWithinAt_iff.mp
    (primitive_cont A.inv_cont 0 (mem_Ici.mpr le_rfl)) (δ / 2) (by positivity)
  have hr' : 0 < min (r / 2) (min (δ / 4) (1 / 2)) := by positivity
  filter_upwards [Ioo_mem_nhdsGT hr'] with ε hε
  obtain ⟨he, h₁, h₂, h₃⟩ := (show 0 < ε ∧ ε < r / 2 ∧ ε < δ / 4 ∧ ε < 1 / 2 by
    simpa only [mem_Ioo, lt_min_iff] using hε)
  have e : 0 ≤ 2 * ε := by positivity
  have hh := h (mem_Ici.mpr e) (by rw [Real.dist_eq, sub_zero, abs_of_nonneg e]; linarith)
  rw [Real.dist_eq, primitive_zero, sub_zero] at hh
  intro s hs
  rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (eq45 n A he hs))]
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  exact (eq46_uniform n A he hs).trans_lt (by
    linarith [power_le_self (p := (n : ℝ) + 1 + ε) e (by linarith) (by linarith),
      (abs_lt.mp hh).2])

private theorem small_error (n : ℕ) (hn : 0 < n) (A : Assumption ϕ)
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ∀ s ∈ Icc 0 (2 * ε),
      s ≤ 1 ∧ s ^ ((n : ℝ) + ε) + 2 / ϕ s < δ := by
  obtain ⟨r, hr, h⟩ := Metric.continuousWithinAt_iff.mp
    (A.inv_cont 0 (mem_Ici.mpr le_rfl)) (δ / 4) (by positivity)
  have hr' : 0 < min (r / 2) (min (δ / 4) (1 / 2)) := by positivity
  filter_upwards [Ioo_mem_nhdsGT hr'] with ε hε
  obtain ⟨he, h₁, h₂, h₃⟩ := (show 0 < ε ∧ ε < r / 2 ∧ ε < δ / 4 ∧ ε < 1 / 2 by
    simpa only [mem_Ioo, lt_min_iff] using hε)
  refine ⟨he, fun s hs => ?_⟩
  have h₀ := h (mem_Ici.mpr hs.1)
    (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]; linarith [hs.2])
  rw [Real.dist_eq, A.zero, div_zero, sub_zero] at h₀
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hu : s ≤ 1 := by linarith [hs.2]
  refine ⟨hu, ?_⟩
  rw [show 2 / ϕ s = 2 * (1 / ϕ s) by ring]
  linarith [power_le_self (p := (n : ℝ) + ε) hs.1 hu (by linarith),
    (abs_lt.mp h₀).2, hs.2]

theorem lemma43_inv (n : ℕ) (hn : 0 < n) (A : Assumption ϕ) :
    TendstoUniformlyOn (fun ε s => 1 / perturbed n ϕ ε s) (fun s => 1 / ϕ s)
      (𝓝[>] 0) (Ici 0) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro δ hδ
  filter_upwards [small_error n hn A δ hδ] with ε hε
  intro s hs
  rcases le_total (2 * ε) s with h | h
  · simpa only [perturbed_large n ϕ hε.1 h, dist_self] using hδ
  rw [Real.dist_eq]
  exact (eq47 n A hε.1 hs).trans_lt (hε.2 s ⟨hs, h⟩).2

theorem lemma43_ratio (n : ℕ) (hn : 0 < n) (A : Assumption ϕ) :
    TendstoUniformlyOn (fun ε s => s / perturbed n ϕ ε s) (fun s => s / ϕ s)
      (𝓝[>] 0) (Ici 0) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro δ hδ
  filter_upwards [small_error n hn A δ hδ] with ε hε
  intro s hs
  rcases le_total (2 * ε) s with h | h
  · simpa only [perturbed_large n ϕ hε.1 h, dist_self] using hδ
  obtain ⟨h₁, h₂⟩ := hε.2 s ⟨hs, h⟩
  rw [Real.dist_eq]
  exact (eq48 n A hε.1 hs).trans_lt ((mul_le_of_le_one_left
    (add_nonneg (Real.rpow_nonneg hs _) (div_nonneg (by norm_num) (A.nonneg hs))) h₁).trans_lt h₂)

end Orlicz.Approx
