import Orlicz.CounterTimeMap

/-! # Uniform estimates on the shrinking tube -/

noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff NNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical ChristoffelMinkowski.Short
open TauCeti TauCeti.ParabolicSpaceTime
open ParabolicCurvature.Analysis

namespace Orlicz.Counter.Time

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000

attribute [local instance] derivativesGroup derivativesSpace bilinearGroup bilinearSpace
  dualGroup dualSpace derivativesFinite

variable {α : ℝ≥0} {ε : ℝ} {p : ℝ × ℝ} {b : Space 2 α} {w : Ambient 2 → ℝ}

variable {a : ℝ}

theorem tube_gamma (ha : 0 < a) (x : ℝ) : |gamma a x| ≤ a := by
  rw [gamma,abs_mul,abs_of_pos ha]
  exact mul_le_of_le_one_right ha.le (Real.abs_sin_le_one _)

theorem tube_all {P : ℝ → Prop} (h : ∀ᶠ x in 𝓝[>] (0:ℝ), P x) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ x ∈ Ioc 0 r, P x := by
  obtain ⟨d,hd,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  filter_upwards [Ioo_mem_nhdsGT hd] with r hr
  exact fun _ hx => hs ⟨hx.1,hx.2.trans_lt hr.2⟩

theorem tube_uniform {S : ℝ × ℝ → Prop} (h : ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), S p) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ (m : ℕ) (Q : ℝ → Prop), (∀ᶠ x in 𝓝[>] (0:ℝ), Q x) →
      ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ s : State α, s ∈ tube (admissible ε) a r m → S s.1 ∧ Q s.1.1 := by
  obtain ⟨d,hd,hb⟩ := Metric.mem_nhds_iff.mp h
  filter_upwards [Ioo_mem_nhdsGT (half_pos hd)] with a ha
  intro m Q hQ
  filter_upwards [Ioo_mem_nhdsGT hd,tube_all hQ,
    tube_all (ell_tendsto.eventually (gt_mem_nhds (half_pos hd)))] with r hr hq hl
  intro s hs
  refine ⟨hb ?_,hq _ hs.1⟩
  rw [mem_ball_zero_iff,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hs.1.1]
  refine max_lt (hs.1.2.trans_lt hr.2) ?_
  have h₁ := tube_gamma ha.1 s.1.1
  have h₂ : ell s.1.1 < d/2 := hl _ hs.1
  have h₃ := hs.2.1
  rw [abs_lt]
  rw [abs_le] at h₁ h₃
  constructor <;> linarith [ha.2]

end Orlicz.Counter.Time
