import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Tactic

/-!
# The perturbation in Section 4.2

The value of the speed at zero is a convention. Its reciprocal extends continuously
by zero. All integrals and estimates involve only the nonnegative half-line.
-/

noncomputable section
namespace Orlicz.Approx

open Filter Set MeasureTheory Topology

def primitive (ϕ : ℝ → ℝ) (s : ℝ) := ∫ t in (0 : ℝ)..s, 1 / ϕ t

/-- Assumption 4.1. -/
structure Assumption (ϕ : ℝ → ℝ) : Prop where
  zero : ϕ 0 = 0
  pos : ∀ s, 0 < s → 0 < ϕ s
  cont : ContinuousOn ϕ (Ioi 0)
  blow : Tendsto ϕ (𝓝[>] 0) atTop
  growth : Tendsto (primitive ϕ) atTop atTop

def cutoff (ε s : ℝ) := Real.smoothTransition ((s - ε) / ε)

/-- The speed in (4.2). -/
def perturbed (n : ℕ) (ϕ : ℝ → ℝ) (ε s : ℝ) :=
  (1 - cutoff ε s) * s ^ (-(n : ℝ) - ε) + cutoff ε s * ϕ s

/-- The additive constant in (4.3) depends on the original primitive. -/
def energy (n : ℕ) (ϕ : ℝ → ℝ) (ε s : ℝ) :=
  primitive (perturbed n ϕ ε) s + primitive ϕ (2 * ε)

theorem perturbed_small (n : ℕ) (ϕ : ℝ → ℝ) {ε s : ℝ} (he : 0 < ε) (hs : s ≤ ε) :
    perturbed n ϕ ε s = s ^ (-(n : ℝ) - ε) := by
  have h : cutoff ε s = 0 := Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) he.le)
  simp [perturbed, h]

theorem perturbed_large (n : ℕ) (ϕ : ℝ → ℝ) {ε s : ℝ} (he : 0 < ε) (hs : 2 * ε ≤ s) :
    perturbed n ϕ ε s = ϕ s := by
  have h : cutoff ε s = 1 := Real.smoothTransition.one_of_one_le
    ((le_div_iff₀ he).mpr (by linarith))
  simp [perturbed, h]

theorem perturbed_zero (n : ℕ) (ϕ : ℝ → ℝ) {ε : ℝ} (he : 0 < ε) :
    perturbed n ϕ ε 0 = 0 := by
  rw [perturbed_small n ϕ he he.le, Real.zero_rpow (by linarith [Nat.cast_nonneg (α := ℝ) n])]

variable {ϕ : ℝ → ℝ} {ε s : ℝ}

theorem Assumption.nonneg (A : Assumption ϕ) (hs : 0 ≤ s) : 0 ≤ ϕ s := by
  rcases hs.eq_or_lt with rfl | h
  · exact A.zero.ge
  exact (A.pos _ h).le

theorem Assumption.inv_cont (A : Assumption ϕ) : ContinuousOn (fun s => 1 / ϕ s) (Ici 0) := by
  intro x hx
  rcases (show 0 ≤ x from hx).eq_or_lt with rfl | h
  · apply continuousWithinAt_Ioi_iff_Ici.mp
    change Tendsto _ _ (𝓝 (1 / ϕ 0))
    simpa [A.zero, one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp A.blow
  exact (continuousAt_const.div (A.cont.continuousAt (Ioi_mem_nhds h))
    (A.pos _ h).ne').continuousWithinAt

theorem perturbed_pos (n : ℕ) (A : Assumption ϕ) (ε : ℝ) (hs : 0 < s) :
    0 < perturbed n ϕ ε s := by
  have h : 0 ≤ cutoff ε s := Real.smoothTransition.nonneg _
  have g : cutoff ε s ≤ 1 := Real.smoothTransition.le_one _
  have f := A.pos _ hs
  have p := Real.rpow_pos_of_pos hs (-(n : ℝ) - ε)
  unfold perturbed
  rcases h.eq_or_lt with h | h
  · rw [← h]
    simpa
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr g) p.le) (mul_pos h f)

theorem perturbed_cont (n : ℕ) (A : Assumption ϕ) (ε : ℝ) :
    ContinuousOn (perturbed n ϕ ε) (Ioi 0) := by
  have hw : Continuous (cutoff ε) :=
    Real.smoothTransition.continuous.comp ((continuous_id.sub continuous_const).div_const ε)
  exact ((continuousOn_const.sub hw.continuousOn).mul
    (continuousOn_id.rpow_const (fun _ hx => Or.inl (ne_of_gt hx)))).add
      (hw.continuousOn.mul A.cont)

theorem perturbed_inv_small (n : ℕ) (ϕ : ℝ → ℝ) (he : 0 < ε) (hs : 0 ≤ s) (h : s ≤ ε) :
    1 / perturbed n ϕ ε s = s ^ ((n : ℝ) + ε) := by
  rw [perturbed_small n ϕ he h, show -(n : ℝ) - ε = -((n : ℝ) + ε) by ring,
    Real.rpow_neg hs, one_div, inv_inv]

theorem perturbed_inv_cont (n : ℕ) (A : Assumption ϕ) (he : 0 < ε) :
    ContinuousOn (fun s => 1 / perturbed n ϕ ε s) (Ici 0) := by
  intro x hx
  rcases (show 0 ≤ x from hx).eq_or_lt with rfl | h
  · have hc : ContinuousWithinAt (fun s : ℝ => s ^ ((n : ℝ) + ε)) (Ici 0) 0 :=
      continuousWithinAt_id.rpow_const (Or.inr (by positivity))
    apply hc.congr_of_eventuallyEq _ (perturbed_inv_small n ϕ he le_rfl he.le)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds he)]
      with s hs h using perturbed_inv_small n ϕ he hs h
  exact (continuousAt_const.div ((perturbed_cont n A ε).continuousAt (Ioi_mem_nhds h))
    (perturbed_pos n A ε h).ne').continuousWithinAt

theorem perturbed_nonneg (n : ℕ) (A : Assumption ϕ) (he : 0 < ε) (hs : 0 ≤ s) :
    0 ≤ perturbed n ϕ ε s := by
  rcases hs.eq_or_lt with rfl | h
  · exact (perturbed_zero n ϕ he).ge
  exact (perturbed_pos n A ε h).le

/-- The convex combination is at least the smaller of the two speeds. -/
theorem eq44 (n : ℕ) (A : Assumption ϕ) (he : 0 < ε) (hs : 0 ≤ s) :
    1 / perturbed n ϕ ε s ≤ 1 / ϕ s + s ^ ((n : ℝ) + ε) := by
  rcases hs.eq_or_lt with rfl | h
  · rw [perturbed_inv_small n ϕ he le_rfl he.le, A.zero]
    simp
  have hw : 0 ≤ cutoff ε s := Real.smoothTransition.nonneg _
  have gw : cutoff ε s ≤ 1 := Real.smoothTransition.le_one _
  have hf := A.pos s h
  have hp := Real.rpow_pos_of_pos h (-(n : ℝ) - ε)
  rcases le_total (ϕ s) (s ^ (-(n : ℝ) - ε)) with H | H
  · apply le_trans _ (le_add_of_nonneg_right (Real.rpow_nonneg h.le _))
    apply one_div_le_one_div_of_le hf
    unfold perturbed
    nlinarith [mul_nonneg (sub_nonneg.mpr gw) (sub_nonneg.mpr H)]
  apply le_trans _ (le_add_of_nonneg_left (one_div_nonneg.mpr hf.le))
  have hid : s ^ ((n : ℝ) + ε) = 1 / s ^ (-(n : ℝ) - ε) := by
    rw [show -(n : ℝ) - ε = -((n : ℝ) + ε) by ring, Real.rpow_neg h.le, one_div, inv_inv]
  rw [hid]
  apply one_div_le_one_div_of_le hp
  unfold perturbed
  nlinarith [mul_nonneg hw (sub_nonneg.mpr H)]

end Orlicz.Approx
