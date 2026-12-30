import Orlicz.CounterInterpolation
import Orlicz.CounterTimeEnergy
import ParabolicCurvature.Analysis.Response

/-! # An estimate for the last unit of time -/

noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff NNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical ChristoffelMinkowski.Short
open TauCeti TauCeti.ParabolicSpaceTime
open ParabolicCurvature.Analysis
open MvPolynomial

namespace Orlicz.Counter.Time

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 750000

attribute [local instance] derivativesGroup derivativesSpace bilinearGroup bilinearSpace
  dualGroup dualSpace derivativesFinite

open ParabolicCurvature ParabolicCurvature.Evolution

namespace Spectrum

open Continuation

theorem unit_normal {x : Ambient 2} (hx : x ≠ 0) (v : Ambient 2) :
    ⟪unit x,fderiv ℝ unit x v⟫ = 0 := by
  have hd := ((unit_smooth hx).differentiableAt (by simp)).hasFDerivAt
  have hh : (fun y : Ambient 2 => ⟪unit y,unit y⟫) =ᶠ[𝓝 x] fun _ => 1 := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    rw [real_inner_self_eq_norm_sq,show ‖unit y‖ = 1 from norm_dir ⟨_,unit_mem hy⟩,one_pow]
  have he := (hd.inner ℝ hd).unique
    ((hasFDerivAt_const (𝕜 := ℝ) (1:ℝ) x).congr_of_eventuallyEq hh)
  have he' := congrArg (fun f : Ambient 2 →L[ℝ] ℝ => f v) he
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,
    fderivInnerCLM_apply] at he'
  rw [real_inner_comm (unit x) (fderiv ℝ unit x v)] at he'
  change _ = (0:ℝ) at he'
  linarith

theorem unit_bound {x : Ambient 2} (hx : x ≠ 0) {w : Ambient 2 → ℝ}
    (hw : DifferentiableAt ℝ w (unit x)) :
    ‖fderiv ℝ (w ∘ unit) x‖ ≤ ‖delta w (unit x)‖ * ‖fderiv ℝ unit x‖ := by
  rw [fderiv_comp _ hw ((unit_smooth hx).differentiableAt (by simp))]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun v => ?_)
  rw [ContinuousLinearMap.comp_apply]
  have he : fderiv ℝ w (unit x) (fderiv ℝ unit x v) =
      ⟪fderiv ℝ unit x v,Analysis.slope w (unit x)⟫ := by
    unfold Analysis.slope
    rw [projected_inner,projection_apply,Newton.project,unit_normal hx,zero_smul,sub_zero,
      raiseL_apply,Newton.raise_inner]
  rw [he,mul_comm ‖delta w _‖,mul_right_comm]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul ((fderiv ℝ unit x).le_opNorm v)
    (norm_snd_le (delta w (unit x))) (norm_nonneg _) (by positivity))

theorem lip_space :
    ∃ B : ℝ, 0 < B ∧ ∀ (w : Ambient 2 → ℝ) (M : ℝ),
      (∀ u : S, ContDiffAt ℝ 2 w u.val) → 0 ≤ M → (∀ u : S, ‖delta w u.val‖ ≤ M) →
      ∀ u v : S, dist (w u.val) (w v.val) ≤ B*M*dist u v := by
  have hc : IsCompact (belt 2) := isCompact_closedBall (0 : Ambient 2) 2 |>.of_isClosed_subset
    (isClosed_Icc.preimage continuous_norm) (fun x hx => by
      rw [mem_closedBall,dist_zero_right]; exact hx.2)
  have hn (x : Ambient 2) (hx : x ∈ belt 2) : x ≠ 0 :=
    norm_ne_zero_iff.mp (ne_of_gt (lt_of_lt_of_le (by norm_num) hx.1))
  obtain ⟨D,hD⟩ := hc.exists_bound_of_continuousOn (f := fderiv ℝ unit) (fun x hx =>
    ((unit_smooth (hn x hx)).fderiv_right (m := ∞) (by simp)).continuousAt.continuousWithinAt)
  refine ⟨4*(1+|D|),by positivity,?_⟩
  intro w M hw hM hb u v
  let L := (1+|D|)*M
  have he (x) (hx : x ∈ belt 2) : DifferentiableAt ℝ w (unit x) :=
    (hw ⟨_,unit_mem (hn x hx)⟩).differentiableAt (by decide)
  have hf (x) (hx : x ∈ belt 2) : DifferentiableAt ℝ (w ∘ unit) x :=
    (he x hx).comp _ ((unit_smooth (hn x hx)).differentiableAt (by simp))
  have hg (x) (hx : x ∈ belt 2) : ‖(w ∘ unit) x‖ ≤ L :=
    ((norm_fst_le (delta w (unit x)).1.2).trans ((norm_snd_le _).trans
      ((norm_fst_le _).trans (hb ⟨_,unit_mem (hn x hx)⟩)))).trans
        (le_mul_of_one_le_left hM (le_add_of_nonneg_right (abs_nonneg _)))
  have hi (x) (hx : x ∈ belt 2) : ‖fderiv ℝ (w ∘ unit) x‖ ≤ L := by
    apply (unit_bound (hn x hx) (he x hx)).trans
    unfold L
    rw [mul_comm (1+|D|)]
    exact mul_le_mul (hb ⟨_,unit_mem (hn x hx)⟩) (by linarith [hD x hx, le_abs_self D])
      (norm_nonneg _) hM
  have h := belt_lip (show 0 ≤ L by unfold L; positivity) hf hg hi u v
  simpa only [Function.comp_apply,unit,norm_dir,inv_one,one_smul,L,← mul_assoc] using h

variable {α : ℝ≥0} {D : Ambient 2 → Rate 2}

def solves (D : Ambient 2 → Rate 2) {T : ℝ} (a : Jets 2 α T) (u : ℝ → Ambient 2 → ℝ) :=
  ∀ t : Icc (0:ℝ) T, Represents (trace t a) (u t) ∧ ∀ x : S,
    HasDerivWithinAt (fun r => u r x.val) (D x.val (delta (u t) x.val)) (Icc 0 T) t

theorem space_bound {a : Jets 2 α 1} {u : ℝ → Ambient 2 → ℝ} (h : solves D a u)
    (t : Icc (0:ℝ) 1) (x : S) : ‖delta (u t) x.val‖ ≤ ‖a‖ := by
  rw [← (h t).1.2]
  exact a.norm_apply_le _

theorem lip_slab (hd : SmoothRate D) :
    ∃ B : ℝ, 0 < B ∧ ∀ {a : Jets 2 α 1} {u : ℝ → Ambient 2 → ℝ}, solves D a u →
      ∀ p q : Cyl S 1, dist (u p.val.time p.val.space.val) (u q.val.time q.val.space.val) ≤
        B * ‖a‖ * dist p q := by
  have hc : Continuous (fun x : S => ‖D x.val‖) := @Continuous.norm S (Rate 2) _ _ _ (rate_cont hd)
  obtain ⟨K,hK⟩ := isCompact_univ.bddAbove_image hc.continuousOn
  obtain ⟨C,hC,hc⟩ := lip_space
  let B := max C K
  have hb : 0 < B := lt_max_of_lt_left hC
  refine ⟨_,hb,?_⟩
  intro a u h p q
  let x := p.val.space
  let y := q.val.space
  let s := slabTime p
  let t := slabTime q
  have h₁ : dist (u s x.val) (u s y.val) ≤ B * ‖a‖ * dist x y :=
    (hc (u s) ‖a‖ (h s).1.1 (norm_nonneg _) (space_bound h s) x y).trans
      (by unfold B; gcongr; exact le_max_left _ _)
  let f (z : ℝ) := u z y.val
  have hf (z) (hz : z ∈ Icc (0:ℝ) 1) : HasDerivWithinAt f (D y.val (delta (u z) y.val))
      (Icc 0 1) z := (h ⟨z,hz⟩).2 y
  have hg (z) (hz : z ∈ Icc (0:ℝ) 1) : ‖derivWithin f (Icc 0 1) z‖ ≤ B * ‖a‖ := by
    rw [(hf z hz).derivWithin (uniqueDiffOn_Icc zero_lt_one z hz)]
    exact ((D y.val).le_of_opNorm_le ((hK ⟨y,trivial,rfl⟩).trans (le_max_right C K)) _).trans
      (mul_le_mul_of_nonneg_left (space_bound h ⟨z,hz⟩ y) hb.le)
  have h₂ : dist (u s y.val) (u t y.val) ≤ B*‖a‖ * √|s.val-t.val| := by
    rw [dist_eq_norm]
    apply ((convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_derivWithin_le
      (fun z hz => (hf z hz).differentiableWithinAt) hg t.prop s.prop).trans
    rw [Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.le_sqrt_of_sq_le
    rw [pow_two]
    exact mul_le_of_le_one_left (abs_nonneg _)
      (abs_le.mpr ⟨by linarith [s.prop.1,t.prop.2],by linarith [s.prop.2,t.prop.1]⟩)
  rw [slab_dist,mul_add]
  exact (dist_triangle _ (u s y.val) _).trans (add_le_add h₁ h₂)

end Spectrum
end Orlicz.Counter.Time
