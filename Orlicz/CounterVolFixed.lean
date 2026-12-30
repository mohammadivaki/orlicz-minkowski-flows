import Orlicz.CounterVolWeight

/-! # The Volterra equation on a short interval

Dividing the unknown by η(x)x⁻⁶ gives a contraction in the uniform norm.
The interval is open, since the quotient can oscillate at zero.
-/

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Orlicz.Counter

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 650000

namespace Vol

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {b x : ℝ}

open scoped NNReal

abbrev Op (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] E

variable {Q Q' : ℝ → ℝ → Op E} {F : ℝ → E}

def rect (b : ℝ) := Ioo 0 b ×ˢ Ico 0 b

omit [CompleteSpace E] in
theorem action (hQ : ContinuousOn Q.uncurry (rect b)) (hF : ContinuousOn F (Ico 0 b)) :
    ContinuousOn (fun p : ℝ × ℝ => Q p.1 p.2 (F p.2)) (rect b) :=
  hQ.clm_apply (hF.comp continuousOn_snd fun _ h => h.2)

theorem action_deriv (hQ : ContinuousOn Q.uncurry (rect b))
    (hQ' : ContinuousOn Q'.uncurry (rect b))
    (hD : ∀ t ∈ Ioo 0 b, ∀ s ∈ Ico 0 b, HasDerivAt (fun r => Q r s) (Q' t s) t)
    (hF : ContinuousOn F (Ico 0 b)) (hx : x ∈ Ioo 0 b) :
    HasDerivAt (fun t => ∫ s in (0:ℝ)..t, Q t s (F s))
      ((∫ s in (0:ℝ)..x, Q' x s (F s)) + Q x x (F x)) x := by
  obtain ⟨d,hxd,hdb⟩ := exists_between hx.2
  have hs : (Ioo 0 d ×ˢ Icc 0 d) ⊆ rect b :=
    Set.prod_mono (Ioo_subset_Ioo_right hdb.le) (Icc_subset_Ico_right hdb)
  refine moving (f:=fun t s => Q t s (F s)) (g:=fun t s => Q' t s (F s))
    ⟨hx.1,hxd⟩ ((action hQ hF).mono hs) ((action hQ' hF).mono hs) ?_
  intro t ht s h
  have hv := hs (show (t,s) ∈ (Ioo 0 d ×ˢ Icc 0 d) from ⟨ht,h⟩)
  simpa only [map_zero,add_zero] using (hD t hv.1 s hv.2).clm_apply (hasDerivAt_const t (F s))

open intervalIntegral

omit [CompleteSpace E] in
theorem action_le {C D : ℝ} (hc : 0 ≤ C) (hd : 0 ≤ D)
    (hQ : ContinuousOn (Q x) (Icc 0 x)) (hF : ContinuousOn F (Icc 0 x))
    (hq : ∀ s ∈ Ioo 0 x, ‖Q x s‖ ≤ C) (hf : ∀ s ∈ Ioo 0 x, ‖F s‖ ≤ D * err 6 s)
    (hx : 0 < x) (hx' : x ≤ 1) :
    ‖∫ s in (0:ℝ)..x, Q x s (F s)‖ ≤ C * D * err 1 x := by
  refine weighted_integral hx hx' (mul_nonneg hc hd) (hQ.clm_apply hF) ?_
  intro s hs
  rw [mul_assoc]
  exact ((Q x s).le_opNorm _).trans (mul_le_mul (hq s hs) (hf s hs) (norm_nonneg _) hc)

def linearPart (Q : ℝ → ℝ → Op E) (w : Space b E) (x : ℝ) : E :=
  (err 5 x)⁻¹ • (∫ s in (0:ℝ)..x, Q x s (scaled w s))

omit [CompleteSpace E] in
theorem linearPart_sub (hQ : ContinuousOn Q.uncurry (rect b))
    (w v : Space b E) (hx : x ∈ Ioo 0 b) :
    linearPart Q (w-v) x = linearPart Q w x - linearPart Q v x := by
  have hi (u : Space b E) : IntervalIntegrable (fun s => Q x s (scaled u s)) volume 0 x := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hx.1.le]
    exact ((hQ.uncurry_left x hx).clm_apply (scaled_cont u)).mono (Icc_subset_Ico_right hx.2)
  simp only [linearPart,scaled_sub,Pi.sub_apply,map_sub,intervalIntegral.integral_sub (hi w) (hi v),
    smul_sub]

omit [CompleteSpace E] in
theorem linearPart_le {C : ℝ} (hb : b ≤ 1) (hc : 0 ≤ C) (hs : C*b^4 ≤ 1/2)
    (hQ : ContinuousOn Q.uncurry (rect b)) (hq : ∀ x ∈ Ioo 0 b, ∀ s ∈ Ico 0 b, ‖Q x s‖ ≤ C)
    (w : Space b E) (hx : x ∈ Ioo 0 b) : ‖linearPart Q w x‖ ≤ (1/2:ℝ) * ‖w‖ := by
  have hi := Icc_subset_Ico_right (b:=0) hx.2
  have hs' (s) (h : s ∈ Ioo 0 x) : s ∈ Ioo 0 b := ⟨h.1,h.2.trans hx.2⟩
  have H := action_le (Q:=Q) hc (norm_nonneg _) ((hQ.uncurry_left x hx).mono hi)
    ((scaled_cont w).mono hi) (fun s hh => hq _ hx s (hi (Ioo_subset_Icc_self hh)))
    (fun s hh => scaled_bound w (hs' s hh)) hx.1 (hx.2.le.trans hb)
  have he := err_pos 5 hx.1
  rw [linearPart,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr he)]
  refine (mul_le_mul_of_nonneg_left H (inv_pos.mpr he).le).trans ?_
  have hd : (err 5 x)⁻¹ * (C * ‖w‖ * err 1 x) = C*x^4*‖w‖ := by
    have := eta_pos x
    have := hx.1
    unfold err
    field_simp
  rw [hd]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1.le hx.2.le 4) hc).trans hs) (norm_nonneg _)

/-- The equation has a solution of size O(η x⁻⁶) for all sufficiently small b. -/
theorem solve {A : ℝ → E} {C : ℝ}
    (hb : b ≤ 1) (hc : 0 ≤ C) (hs : C*b^4 ≤ 1/2)
    (hA : ContinuousOn A (Ioo 0 b)) (ha : ∀ t ∈ Ioo 0 b, ‖A t‖ ≤ C)
    (hQ : ContinuousOn Q.uncurry (rect b)) (hq : ∀ t ∈ Ioo 0 b, ∀ s ∈ Ico 0 b, ‖Q t s‖ ≤ C)
    (hQ' : ContinuousOn Q'.uncurry (rect b))
    (hD : ∀ t ∈ Ioo 0 b, ∀ s ∈ Ico 0 b, HasDerivAt (fun r => Q r s) (Q' t s) t) :
    ∃ (F : ℝ → E) (D : ℝ), 0 ≤ D ∧ (∀ t ≤ 0, F t = 0) ∧ ContinuousOn F (Ico 0 b) ∧
      (∀ t ∈ Ioo 0 b, ‖F t‖ ≤ D * err 6 t) ∧
      ∀ t ∈ Ioo 0 b, F t = err 6 t • A t + t⁻¹ • ∫ s in (0:ℝ)..t, Q t s (F s) := by
  have hh (w : Space b E) : ContinuousOn (linearPart Q w) (Ioo 0 b) := by
    intro t ht
    have hd := action_deriv hQ hQ' hD (scaled_cont w) ht
    exact (((err_cont 5 ht.1).inv₀ (err_pos _ ht.1).ne').smul hd.continuousAt).continuousWithinAt
  have hL (w : Space b E) {t : ℝ} (ht : t ∈ Ioo 0 b) := linearPart_le hb hc hs hQ hq w ht
  let G (w : Space b E) : Space b E :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun t : Ioo (0:ℝ) b => A t.val + linearPart Q w t.val)
      (hA.add (hh w)).domRestrict (C + (1/2:ℝ)*‖w‖) fun t =>
      (norm_add_le _ _).trans (add_le_add (ha _ t.prop) (hL w t.prop))
  have hg (w : Space b E) (t : Ioo (0:ℝ) b) :
      G w t = A t.val + linearPart Q w t.val := rfl
  have hk : ContractingWith (1/2 : ℝ≥0) G := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun w v =>
      (BoundedContinuousFunction.dist_le (by positivity)).mpr fun t => ?_⟩
    rw [hg,hg,dist_add_left,dist_eq_norm,← linearPart_sub hQ _ _ t.prop,dist_eq_norm]
    simpa using hL (w-v) t.prop
  let w := ContractingWith.fixedPoint G hk
  have he : G w = w := hk.fixedPoint_isFixedPt
  refine ⟨scaled w,‖w‖,norm_nonneg _,fun t ht => dite_eq_right ?_,scaled_cont w,
    fun _ ht => scaled_bound w ht,fun t ht => ?_⟩
  · exact fun h => h.1.not_ge ht
  have hv := hg w ⟨t,ht⟩
  rw [he] at hv
  rw [scaled_value _ ht,hv,smul_add,linearPart,smul_smul]
  have hw : err 6 t * (err 5 t)⁻¹ = t⁻¹ := by
    have := eta_pos t
    have := ht.1
    unfold err
    field_simp
  rw [hw]

end Vol

end Orlicz.Counter
