import Orlicz.NormalizedShortTime
import Orlicz.Symmetry

/-! # Dependence on the prescribed coefficient

At a spatial maximum of the support ratio, the error due to the two
coefficients is at most their uniform distance times the ratio. Subtract
a linear function of time and apply the maximum principle.
-/

noncomputable section

open Set Filter Topology MeasureTheory ConvexBody
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace Orlicz.Nonlocal

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000

variable {n : ℕ} {a b t T U : ℝ} {μ : Measure (Directions n)} {f : Profile n}
    {ϕ : ℝ → ℝ} {Y Z : ℝ → Surface n} {u : Directions n} {M N : Surface n}
    {η ξ : C(Icc (0:ℝ) T,ℝ)}

theorem lipschitz_on_segment {g : ℝ → ℝ} (ha : 0 < a) (hg : ContDiffOn ℝ ∞ g (Ioi 0)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |g x - g y| ≤ L * |x-y| := by
  have hs : LocallyLipschitzOn (Icc a b) g := by
    intro x hx
    have hc : ContDiffAt ℝ 1 g x :=
      (hg.contDiffAt (Ioi_mem_nhds (ha.trans_le hx.1))).of_le (by simp)
    obtain ⟨B,V,hV,h⟩ := hc.exists_lipschitzOnWith
    exact ⟨B,V,mem_nhdsWithin_of_mem_nhds hV,h⟩
  obtain ⟨L,hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact isCompact_Icc hs
  exact ⟨L,by positivity,fun x hx y hy => by
    simpa only [Real.dist_eq] using hL.dist_le_mul x hx y hy⟩

private theorem density_contact (ha : 0 < a)
    (h : ∀ w, M.h w ≤ a * N.h w) (he : M.h u = a * N.h u) :
    M.σ u ≤ a ^ n * N.σ u := by
  let R := fun i => a * N.radii u i
  have hc : ∀ w, M.h w - a * N.h w ≤ M.h u - a * N.h u := by
    rw [he,sub_self]
    exact fun w => sub_nonpos.mpr (h w)
  have hr (i : Fin n) : M.radii u (Tuple.sort (M.radii u) i) ≤ R (Tuple.sort R i) := by
    have hh := (M.principal u).compare ((N.principal u).scale ha) hc i
    rw [he,sub_self,add_zero] at hh
    exact hh
  rw [← M.density,← N.density,← pk_scale,← pk_perm n (M.radii u) (Tuple.sort (M.radii u)),
    ← pk_perm n R (Tuple.sort R)]
  exact pk_mono _ (fun _ => ((M.principal _).1 _).le) hr

theorem Forced.height_cont (H : Forced f ϕ T η Y) :
    ContinuousOn (fun p : ℝ × Directions n => (Y p.1).h p.2) (Icc 0 T ×ˢ univ) := by
  have hh := H.spatial.joint.continuousOn.comp
    (f:=fun p : ℝ × Directions n => (p.1,p.2.val)) (s:=Icc 0 T ×ˢ univ)
    (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)).continuousOn
    (fun p hp => ⟨hp.1,LabelFlow.offZero_dir p.2⟩)
  simpa only [Function.comp_def,Function.uncurry,supportPath_value] using hh

/-- The factor on the right tends to one with the length of the
interval, uniformly in the initial surface. -/
theorem response_ratio (d : Datum f μ) (P : Speed ϕ) (ha : 0 < a) (hab : a ≤ b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T : ℝ}, C*T ≤ 1/2 → ∀ {η ξ : C(Icc (0:ℝ) T,ℝ)}
      {Y Z : ℝ → Surface n}, Forced f ϕ T η Y → Forced f ϕ T ξ Z →
      Bounded a b T Y → Bounded a b T Z → Y 0 = Z 0 →
      ∀ t ∈ Icc 0 T, ∀ u, (Y t).h u ≤ (1 + 2*(b/a)*dist η ξ*T) * (Z t).h u := by
  obtain ⟨L,hL,hl⟩ := lipschitz_on_segment (b:=b) ha
    (g:=fun s => s^n * ϕ s) ((contDiffOn_id.pow n).mul P.smooth)
  let B := ‖f‖ * b * b / a^n
  have hb := ha.trans_le hab
  have hB : 0 ≤ B := by unfold B; positivity
  let C := B*L
  refine ⟨C,mul_nonneg hB hL,?_⟩
  intro T hT η ξ Y Z H J hY hZ h₀ t ht u
  let D := 2*(b/a)*dist η ξ
  have hD : 0 ≤ D := by unfold D; positivity
  let r := fun s x => (Y s).h x / (Z s).h x - D*s
  have hsub : Icc (0:ℝ) t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hr : r t u ≤ 1 := by
    have hc : ContinuousOn r.uncurry (Icc 0 t ×ˢ univ) := by
      exact (((H.height_cont.div J.height_cont (fun p _ => ((Z p.1).pos p.2).ne')).sub
        (continuousOn_const.mul continuousOn_fst))).mono
          (Set.prod_mono hsub Subset.rfl)
    have hi (x) : r 0 x ≤ 1 := by
      simp [r,h₀,((Z 0).pos x).ne']
    refine Symmetry.weighted_maximum (C:=C) hc hi ht.1 ?_ u
    intro s hs x hm h
    let j : Icc (0:ℝ) T := ⟨s,hsub hs⟩
    let X := (Z s).h x
    let V := (Y s).h x
    have hx : 0 < X := (Z s).pos x
    have hv : 0 < V := (Y s).pos x
    have hX : X ∈ Icc a b := (hZ s j.prop x).1
    have hV : V ∈ Icc a b := (hY s j.prop x).1
    have hsD := mul_nonneg hD hs.1
    have hh : 1 < V / X := lt_of_lt_of_le h (sub_le_self _ hsD)
    have hlt : X < V := (one_lt_div hx).mp hh
    have hσ := density_contact (M:=Y s) (N:=Z s) (u:=x) (one_pos.trans hh)
      (fun w => (div_le_iff₀ ((Z s).pos w)).mp ((sub_le_sub_iff_right _).mp (hm w)))
      (div_mul_cancel₀ _ hx.ne').symm
    have hL' := hl V hV X hX
    rw [abs_of_pos (sub_pos.mpr hlt)] at hL'
    have hB' : f x * (Z s).σ x * V / X^n ≤ B :=
      div_le_div₀ (show 0 ≤ ‖f‖ * b * b by positivity)
        (mul_le_mul (mul_le_mul ((le_abs_self _).trans (f.norm_coe_le_norm x))
          (hZ s j.prop x).2 ((Z s).sigma_pos x).le (norm_nonneg _)) hV.2 hv.le
          (mul_nonneg (norm_nonneg _) hb.le))
        (pow_pos ha n) (pow_le_pow_left₀ ha.le hX.1 n)
    have hq := Symmetry.scalar_velocity (η j) hx hlt ((Z s).sigma_pos x)
      (d.pos x) (P.pos V hv) hσ hL ((le_abs_self _).trans hL') hB'
    have hd := ((H.equation s j.prop x).mono hsub).div
      ((J.equation s j.prop x).mono hsub) hx.ne'
    have hd' := hd.sub (((hasDerivAt_id' s).const_mul D).hasDerivWithinAt)
    refine ⟨_,hd',?_⟩
    have he : (ξ j - η j) * (V/X) ≤ D/2 := by
      have hη : ξ j - η j ≤ dist η ξ := by
        rw [dist_comm η ξ]
        have hdist : dist (ξ j) (η j) ≤ dist ξ η := ContinuousMap.dist_apply_le_dist j
        rw [Real.dist_eq] at hdist
        exact (le_abs_self _).trans hdist
      calc
        _ ≤ dist η ξ * (b/a) := mul_le_mul hη
          (div_le_div₀ hb.le hV.2 ha hX.1) (div_pos hv hx).le dist_nonneg
        _ = _ := by unfold D; ring
    have he' : C*s*D ≤ 1/2*D :=
      mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left j.prop.2 (mul_nonneg hB hL)).trans hT) hD
    change ((f x*V*ϕ V*(Y s).σ x - η j*V)*X - V*(f x*X*ϕ X*(Z s).σ x - ξ j*X))/X^2 -
      D*1 ≤ C * (V/X-D*s-1)
    have hid : ((f x*V*ϕ V*(Y s).σ x - η j*V)*X - V*(f x*X*ϕ X*(Z s).σ x - ξ j*X))/X^2 =
        ((f x*V*ϕ V*(Y s).σ x - η j*V)*X - V*(f x*X*ϕ X*(Z s).σ x - η j*X))/X^2 +
        (ξ j-η j)*(V/X) := by field_simp; ring
    rw [hid]
    change _ ≤ C * (V / X - 1) at hq
    linarith only [hq,he,he']
  exact (div_le_iff₀ ((Z t).pos u)).mp
    ((sub_le_iff_le_add.mp hr).trans (add_le_add_right (mul_le_mul_of_nonneg_left ht.2 hD) _))

end Orlicz.Nonlocal
