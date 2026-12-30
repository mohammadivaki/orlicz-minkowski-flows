import Orlicz.ApproxMeasure

/-! # Differentiation of a family of functions on a compact space -/

noncomputable section
namespace Orlicz

open Set Filter Topology MeasureTheory

/-- A continuous family of time derivatives controls the difference quotients
uniformly on the compact space. The interval may contain an endpoint. -/
theorem derivative_of_pointwise {S : Type*} [MetricSpace S] [CompactSpace S]
    {D : Set ℝ} (hd : Convex ℝ D) (F G : ℝ → C(S, ℝ))
    (hc : Continuous (fun t : D => G t.val))
    (he : ∀ t ∈ D, ∀ u, HasDerivWithinAt (fun z => F z u) (G t u) D t) :
    ∀ t ∈ D, HasDerivWithinAt F (G t) D t := by
  intro t ht
  have hc' : ContinuousOn G D := continuousOn_iff_continuous_domRestrict.mpr hc
  rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := Metric.continuousWithinAt_iff.mp (hc' t ht) (ε / 2) (half_pos hε)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t hδ)]
    with r hr hrt
  apply (ContinuousMap.dist_lt_iff hε).mpr
  intro u
  let I := D ∩ Metric.ball t δ
  have hi : Convex ℝ I := hd.inter (convex_ball _ _)
  have he' (z : ℝ) (hz : z ∈ I) : HasDerivWithinAt
      (fun z => F z u - z * G t u) (G z u - G t u) I z := by
    have hl := ((hasDerivAt_id' z).mul_const (G t u)).hasDerivWithinAt (s := I)
    rw [one_mul] at hl
    exact ((he z hz.1 u).mono inter_subset_left).sub hl
  have hb (z : ℝ) (hz : z ∈ I) : ‖G z u - G t u‖ ≤ ε / 2 := by
    rw [← dist_eq_norm]
    exact ((ContinuousMap.dist_lt_iff (half_pos hε)).mp (h hz.1 hz.2) u).le
  have hm := hi.norm_image_sub_le_of_norm_hasDerivWithin_le he' hb
    ⟨ht, Metric.mem_ball_self hδ⟩ ⟨hr.1, hrt⟩
  have hn : r - t ≠ 0 := sub_ne_zero.mpr hr.2
  rw [slope_def_module]
  change dist ((r - t)⁻¹ * (F r u - F t u)) (G t u) < ε
  rw [dist_eq_norm, show (r - t)⁻¹ * (F r u - F t u) - G t u =
      (r - t)⁻¹ * ((F r u - r * G t u) - (F t u - t * G t u)) by field_simp; ring,
    norm_mul, norm_inv, inv_mul_lt_iff₀ (norm_pos_iff.mpr hn), mul_comm ‖r - t‖ ε]
  exact hm.trans_lt (mul_lt_mul_of_pos_right (half_lt_self hε) (norm_pos_iff.mpr hn))

end Orlicz
