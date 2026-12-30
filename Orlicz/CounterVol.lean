import Orlicz.CounterVolConstruction
import Orlicz.CounterPassage

/-! # Prescribing the velocity along the oscillating graph -/

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Orlicz.Counter

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 650000


/-- For small amplitude the speed has the desired derivatives at both thresholds.
The radial and transverse estimates hold throughout the shrinking strip.
The angular velocity tends to zero uniformly there. -/
theorem prescribe_motion {ε : ℝ} (hε : Small ε) (hpos : 0 < ε) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∃ (F : ℝ → Pair) (C : ℝ) (N : ℕ),
      Perturbation F ∧ 0 < C ∧
      (∀ j : ℕ, ∃ (D : ℝ) (m : ℕ), 0 ≤ D ∧
        ∀ᶠ x in 𝓝[>] (0:ℝ), ‖iteratedDeriv j F x‖ ≤ D * err m x) ∧
      (∀ᶠ x in 𝓝[>] (0:ℝ), ∀ y, |y-gamma a x| ≤ ell x →
        Transverse a C N (x,y) (U (Gram ε) (W ε F) x y)) ∧
      ∀ r : ℝ, 0 < r → ∀ᶠ x in 𝓝[>] (0:ℝ), ∀ y, |y-gamma a x| ≤ ell x →
        |U (Gram ε) (W ε F) x y 1| < r := by
  obtain ⟨M,hM,_,hD,hV⟩ := kernels hε hpos
  obtain ⟨K,hK,he⟩ := hM 3
  have hh := Vol.active hε hV hD he
  filter_upwards [self_mem_nhdsWithin,Vol.board_near hh] with a ha h
  change 0 < a at ha
  obtain ⟨d,F,_,hF,hdec,P⟩ := Vol.build hε hK hM he ha h
  obtain ⟨C,H⟩ := P.established
  obtain ⟨L,hL,hl⟩ := H.final_bound
  have hv := Vol.agree ha h hF
  refine ⟨F,L,0,hF,hL,hdec,?_,fun r hr => ?_⟩
  · filter_upwards [hl,hv] with x hx hw
    intro y hy
    rw [hw y hy]
    obtain ⟨h0,h1⟩ := hx (y-gamma a x) hy
    rw [add_sub_cancel] at h0 h1
    refine ⟨h0,?_⟩
    exact (sub_le_self _ (mul_nonneg (mul_nonneg (mul_nonneg hL.le (eta_pos x).le)
      (by simp : 0 ≤ (x⁻¹)^0)) (pow_nonneg (abs_nonneg (y-gamma a x)) _))).trans h1
  · filter_upwards [H.angular_small r hr,hv] with x hx hw
    intro y hy
    rw [hw y hy]
    have ht := hx (y-gamma a x) hy
    rwa [add_sub_cancel] at ht

end Orlicz.Counter
