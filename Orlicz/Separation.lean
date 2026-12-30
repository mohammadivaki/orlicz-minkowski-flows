import Orlicz.Barriers

/-! # The hypotheses of Theorem 2.3 and the powers in Remark 2.4 -/

noncomputable section
open Set Filter Topology
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace Orlicz
variable {n : ℕ} {f : Profile n} {ϕ : ℝ → ℝ} {p : ℝ}

/-- The two inequalities in Theorem 2.3(2). We allow an infinite limit at zero. -/
structure SeparatedLimits (f : Profile n) (ϕ : ℝ → ℝ) : Prop where
  large : limsup (fun s : ℝ => (↑(s ^ n * ϕ s) : EReal)) atTop <
    ⨅ u, (↑(1 / f u) : EReal)
  small : (⨆ u, (↑(1 / f u) : EReal)) <
    liminf (fun s : ℝ => (↑(s ^ n * ϕ s) : EReal)) (𝓝[>] 0)

/-- The pointwise inequalities printed in Theorem 2.3 hold at the extrema of 1/f. -/
theorem SeparatedLimits.of_pointwise (hf : ∀ u, 0 < f u)
    (h : ∀ u, limsup (fun s : ℝ => (↑(s ^ n * ϕ s) : EReal)) atTop < ↑(1 / f u) ∧
        (↑(1 / f u) : EReal) < liminf (fun s : ℝ => (↑(s ^ n * ϕ s) : EReal)) (𝓝[>] 0)) :
    SeparatedLimits f ϕ := by
  have hc : Continuous (fun u => 1 / f u) :=
    continuous_const.div f.continuous (fun u => (hf u).ne')
  have hu : (univ : Set (Directions n)).Nonempty :=
    ⟨Classical.choice (directions_nonempty n), mem_univ _⟩
  obtain ⟨a, _, ha⟩ := isCompact_univ.exists_isMinOn hu hc.continuousOn
  obtain ⟨b, _, hb⟩ := isCompact_univ.exists_isMaxOn hu hc.continuousOn
  exact ⟨(h a).1.trans_le (le_iInf fun u => EReal.coe_le_coe_iff.mpr (ha (mem_univ u))),
    (iSup_le fun u => EReal.coe_le_coe_iff.mpr (hb (mem_univ u))).trans_lt (h b).2⟩

theorem SeparatedLimits.separation (S : SeparatedLimits f ϕ) (hf : ∀ u, 0 < f u) :
    Separation f ϕ := by
  constructor
  · filter_upwards [eventually_lt_of_lt_liminf S.small] with s hs u
    have hu := EReal.coe_lt_coe_iff.mp
      ((le_iSup (fun v => (↑(1 / f v) : EReal)) u).trans_lt hs)
    rw [mul_assoc, mul_comm (ϕ s)]
    exact (div_lt_iff₀' (hf u)).mp hu
  · filter_upwards [eventually_lt_of_limsup_lt S.large] with s hs u
    have hu := EReal.coe_lt_coe_iff.mp
      (hs.trans_le (iInf_le (fun v => (↑(1 / f v) : EReal)) u))
    rw [mul_assoc, mul_comm (ϕ s)]
    exact (lt_div_iff₀' (hf u)).mp hu

/-- Remark 2.4(1). The exponent in the product is n + 1 − p. -/
theorem remark_2_4 (hf : ∀ u, 0 < f u) (hp : (n : ℝ) + 1 < p) :
    SeparatedLimits f (fun s => s ^ (1 - p)) := by
  let e := p - ((n : ℝ) + 1)
  have he : 0 < e := sub_pos.mpr hp
  have h (s : ℝ) (hs : 0 < s) : s ^ n * s ^ (1 - p) = s ^ (-e) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hs]
    congr 1
    unfold e
    ring
  have hl : Tendsto (fun s : ℝ => (↑(s ^ n * s ^ (1 - p)) : EReal)) atTop (𝓝 0) := by
    have h₁ : Tendsto (fun s : ℝ => s ^ n * s ^ (1 - p)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop he).congr'
        ((eventually_gt_atTop 0).mono fun s hs => (h s hs).symm)
    simpa only [EReal.coe_zero, Function.comp_def] using! (continuous_coe_real_ereal.tendsto 0).comp h₁
  have hs : Tendsto (fun s : ℝ => (↑(s ^ n * s ^ (1 - p)) : EReal)) (𝓝[>] 0) (𝓝 ⊤) := by
    have h₁ : Tendsto (fun s : ℝ => s ^ n * s ^ (1 - p)) (𝓝[>] 0) atTop :=
      (tendsto_rpow_neg_nhdsGT_zero (neg_neg_of_pos he)).congr'
        (by filter_upwards [self_mem_nhdsWithin] with s hs using (h s hs).symm)
    exact EReal.tendsto_coe_atTop.comp h₁
  apply SeparatedLimits.of_pointwise hf
  intro u
  rw [hl.limsup_eq, hs.liminf_eq]
  exact ⟨EReal.coe_pos.mpr (one_div_pos.mpr (hf u)), EReal.coe_lt_top _⟩

end Orlicz
