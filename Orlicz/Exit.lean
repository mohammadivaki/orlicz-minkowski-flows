import Orlicz.Length

open Set

namespace Orlicz

/-- At the first time the continuous function reaches δ, it has stayed
at most δ throughout the interval starting at t. -/
theorem first_exit {g : ℝ → ℝ} (hc : ContinuousOn g (Ici 0)) {t δ : ℝ}
    (ht : 0 ≤ t) (h : g t < δ) (bad : ∃ u, t ≤ u ∧ δ < g u) :
    ∃ b, t ≤ b ∧ g b = δ ∧ ∀ z ∈ Icc t b, g z ≤ δ := by
  obtain ⟨u,hu,hu'⟩ := bad
  let G := fun z : ℝ => g (max 0 z)
  have hG : Continuous G :=
    hc.comp_continuous (continuous_const.max continuous_id) (fun x => mem_Ici.mpr (le_max_left 0 x))
  have he (z) (hz : t ≤ z) : G z = g z := congrArg g (max_eq_right (ht.trans hz))
  have hit (z) (hz : t ≤ z) (hz' : δ < g z) : ∃ y ∈ Icc t z, G y = δ :=
    intermediate_value_Icc hz hG.continuousOn ⟨by rw [he _ le_rfl]; exact h.le,
      by rw [he _ hz]; exact hz'.le⟩
  have K : IsCompact (Icc t u ∩ {y | G y = δ}) :=
    isCompact_Icc.inter_right (isClosed_eq hG continuous_const)
  obtain ⟨y,hy,hy'⟩ := hit u hu hu'
  obtain ⟨b,⟨hb,hb'⟩,hmin⟩ := K.exists_isLeast ⟨y,hy,hy'⟩
  refine ⟨b,hb.1,(he b hb.1).symm.trans hb',fun z hz => ?_⟩
  by_contra! hbad
  obtain ⟨w,hw,hw'⟩ := hit z hz.1 hbad
  have hbw : b ≤ w := hmin ⟨⟨hw.1,hw.2.trans (hz.2.trans hb.2)⟩,hw'⟩
  have hwz := le_antisymm hw.2 (hz.2.trans hbw)
  exact hbad.ne ((he z hz.1).symm.trans (hwz ▸ hw')).symm

end Orlicz
