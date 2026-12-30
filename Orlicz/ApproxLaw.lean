import Orlicz.Approx
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Geometry.Manifold.SmoothApprox

/-! # The speed in Theorem 2.6 and its primitive -/

noncomputable section
namespace Orlicz.Approx

open Set Filter Topology MeasureTheory
open scoped ContDiff

/-- The assumptions on the speed common to Theorems 2.6 and 2.7. -/
structure Law (ϕ : ℝ → ℝ) : Prop where
  pos : ∀ s, 0 < s → 0 < ϕ s
  cont : ContinuousOn ϕ (Ioi 0)
  integrable : ∀ s, 0 < s → IntervalIntegrable (fun t => 1 / ϕ t) volume 0 s
  growth : Tendsto (primitive ϕ) atTop atTop

variable {ϕ : ℝ → ℝ}

theorem Assumption.law (A : Assumption ϕ) : Law ϕ :=
  ⟨A.pos, A.cont, fun _ hs => inv_integrable A.inv_cont le_rfl hs.le, A.growth⟩

theorem Law.int (A : Law ϕ) {s : ℝ} (hs : 0 ≤ s) :
    IntervalIntegrable (fun t => 1 / ϕ t) volume 0 s := by
  rcases hs.eq_or_lt with rfl | h
  · exact IntervalIntegrable.refl
  exact A.integrable _ h

theorem Law.mono (A : Law ϕ) : MonotoneOn (primitive ϕ) (Ici 0) := by
  intro a ha b hb hab
  exact intervalIntegral.integral_mono_interval le_rfl ha hab
    (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using
          one_div_nonneg.mpr (A.pos _ ht.1).le) (A.int hb)

theorem Law.cont_primitive (A : Law ϕ) : ContinuousOn (primitive ϕ) (Ici 0) := by
  intro s hs
  have hp : 0 < s + 1 := by linarith [show 0 ≤ s from hs]
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le hp.le).mp (A.integrable _ hp)
  rw [← uIcc_of_le hp.le] at hi
  have hc : ContinuousOn (primitive ϕ) (uIcc 0 (s + 1)) :=
    intervalIntegral.continuousOn_primitive_interval hi
  rw [uIcc_of_le hp.le] at hc
  rw [← continuousWithinAt_inter (Iic_mem_nhds (lt_add_one s))]
  exact hc s ⟨hs, (lt_add_one s).le⟩

theorem Law.deriv (A : Law ϕ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (primitive ϕ) (1 / ϕ s) s := by
  have hc : ContinuousOn (fun s => 1 / ϕ s) (Ioi 0) :=
    continuousOn_const.div A.cont (fun s h => (A.pos s h).ne')
  exact intervalIntegral.integral_hasDerivAt_right (A.integrable _ hs)
    (hc.stronglyMeasurableAtFilter isOpen_Ioi _ hs) (hc.continuousAt (Ioi_mem_nhds hs))

theorem perturbed_assumption (n : ℕ) (A : Assumption ϕ) {ε : ℝ} (he : 0 < ε) :
    Assumption (perturbed n ϕ ε) := by
  refine ⟨perturbed_zero n ϕ he, fun _ hs => perturbed_pos n A ε hs, perturbed_cont n A ε, ?_, ?_⟩
  · apply (tendsto_rpow_neg_nhdsGT_zero (show -(n : ℝ) - ε < 0 by
      linarith [Nat.cast_nonneg (α := ℝ) n])).congr'
    filter_upwards [Ioc_mem_nhdsGT he] with s hs using (perturbed_small n ϕ he hs.2).symm
  have h := energy_growth n A he
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [tendsto_atTop.mp h (b + primitive ϕ (2 * ε))] with s hs
  exact le_of_add_le_add_right hs

/-- Approximate the reciprocal from above in logarithmic coordinates.
The tolerance is at most the reciprocal itself, preserving integrability at zero. -/
theorem Law.smooth_above (A : Law ϕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ p : ℝ → ℝ, p 0 = ϕ 0 ∧ ContDiffOn ℝ ∞ p (Ioi 0) ∧ (∀ s, 0 < s → 0 < p s) ∧
      ∀ s, 0 < s → 1 / ϕ s ≤ 1 / p s ∧ 1 / p s ≤ 1 / ϕ s + δ ∧ 1 / p s ≤ 2 * (1 / ϕ s) := by
  let f (t : ℝ) := 1 / ϕ (Real.exp t)
  have hc : Continuous f := continuous_const.div
    (A.cont.comp_continuous Real.continuous_exp (fun t => Real.exp_pos t))
    (fun t => (A.pos _ (Real.exp_pos t)).ne')
  have hp (t : ℝ) : 0 < f t := one_div_pos.mpr (A.pos _ (Real.exp_pos t))
  let η (t : ℝ) := min (f t) δ / 2
  have hη : Continuous η := (hc.min continuous_const).div_const _
  have hη₀ (t : ℝ) : 0 < η t := half_pos (lt_min (hp t) hδ)
  obtain ⟨g, hg, ha, _⟩ := (hc.add hη).exists_contDiff_approx ⊤ hη hη₀
  have hb (t : ℝ) : f t ≤ g t ∧ g t ≤ f t + min (f t) δ := by
    have h := ha t
    rw [Real.dist_eq, Pi.add_apply] at h
    obtain ⟨h₁, h₂⟩ := abs_lt.mp h
    unfold η at h₁ h₂
    exact ⟨by linarith, by linarith⟩
  have hg₀ (t : ℝ) : 0 < g t := (hp t).trans_le (hb t).1
  let p (s : ℝ) := if 0 < s then 1 / g (Real.log s) else ϕ 0
  have he (s : ℝ) (hs : 0 < s) : p s = 1 / g (Real.log s) := by simp [p, hs]
  refine ⟨p, by simp [p], ?_, fun s hs => (he s hs).symm ▸
    one_div_pos.mpr (hg₀ _), ?_⟩
  · have hgl : ContDiffOn ℝ ∞ (fun s => g (Real.log s)) (Ioi 0) :=
      hg.comp_contDiffOn (Real.contDiffOn_log.mono (fun _ hx => (ne_of_gt hx)))
    exact (contDiffOn_const.div hgl (fun s _ => (hg₀ _).ne')).congr fun s hs => he s hs
  intro s hs
  have h := hb (Real.log s)
  simp only [f, Real.exp_log hs] at h
  rw [he s hs, one_div_one_div]
  refine ⟨h.1, h.2.trans (add_le_add_right (min_le_right _ _) _), ?_⟩
  linarith only [h.2, min_le_left (1 / ϕ s) δ]

theorem Law.smooth_approx (A : Law ϕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ p : ℝ → ℝ, p 0 = ϕ 0 ∧ ContDiffOn ℝ ∞ p (Ioi 0) ∧ Law p ∧
      (∀ s, 0 ≤ s → dist (1 / ϕ s) (1 / p s) ≤ δ) ∧
      (∀ s, 0 ≤ s → primitive ϕ s ≤ primitive p s) ∧
      (∀ s, 0 < s → ϕ s / 2 ≤ p s) := by
  obtain ⟨p, hz, hs, hp, hb⟩ := A.smooth_above hδ
  have hi (s : ℝ) (h : 0 < s) : IntervalIntegrable (fun t => 1 / p t) volume 0 s := by
    apply ((A.integrable _ h).const_mul 2).mono_fun'
    · rw [uIoc_of_le h.le]
      exact ((continuousOn_const.div hs.continuousOn
        (fun s h => (hp s h).ne')).mono (Ioc_subset_Ioi_self)).aestronglyMeasurable
          measurableSet_Ioc
    rw [uIoc_of_le h.le]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_of_nonneg (one_div_pos.mpr (hp _ ht.1)).le]
    exact (hb _ ht.1).2.2
  have hm (s : ℝ) (h : 0 ≤ s) : primitive ϕ s ≤ primitive p s := by
    rcases h.eq_or_lt with rfl | h
    · simp
    exact intervalIntegral.integral_mono_on_of_le_Ioo h.le (A.integrable _ h) (hi _ h)
      (fun t ht => (hb _ ht.1).1)
  have ht := tendsto_atTop_mono' atTop ((eventually_ge_atTop (0 : ℝ)).mono hm) A.growth
  refine ⟨p, hz, hs, ⟨hp, hs.continuousOn, hi, ht⟩, ?_, hm, ?_⟩
  · intro s h
    rcases h.eq_or_lt with rfl | h
    · simpa only [hz, dist_self] using hδ.le
    rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hb _ h).1)]
    linarith only [(hb _ h).2.1]
  intro s h
  have h' := (hb s h).2.2
  rw [mul_one_div, div_le_div_iff₀ (hp s h) (A.pos s h)] at h'
  linarith

end Orlicz.Approx
