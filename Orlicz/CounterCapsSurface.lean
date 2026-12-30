import Orlicz.CounterCapsBase

/-! # The translated profiles define smooth and strictly convex surfaces -/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace Orlicz.Counter

set_option maxHeartbeats 600000
set_option synthInstance.maxSize 1024

open ParabolicCurvature ParabolicCurvature.Analysis ParabolicCurvature.Evolution

theorem eventually_small : ∀ᶠ ε in 𝓝[>] 0, Small ε := by
  let Q : Directions 2 × Directions 2 → ℝ := fun p =>
    Newton.form cubic p.1.val p.2.val p.2.val
  have hd := cubic_smooth.fderiv_right (m := ∞) (by simp)
  have he := hd.fderiv_right (m := ∞) (by simp)
  have hc : Continuous Q := by
    unfold Q Newton.form
    have := hd.continuous
    have := he.continuous
    have := cubic_smooth.continuous
    fun_prop
  obtain ⟨C,hC⟩ := isCompact_univ.bddAbove_image hc.norm.continuousOn
  have ht : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε * C < 1 :=
    ((show Continuous (fun ε : ℝ => ε * C) by fun_prop).continuousWithinAt
      (x := 0) (s := Ioi 0)).eventually (gt_mem_nhds (by simp))
  filter_upwards [ht, Ioo_mem_nhdsGT (by norm_num [R] : 0 < R/2)] with ε hc hε
  refine ⟨hε.1.le, by linarith [hε.2], fun u v => ?_⟩
  have hh : Newton.Smooth cubic := fun _ => cubic_smooth.contDiffAt
  rw [show Hext ε = fun w => (fun _ : Ambient 2 => (1:ℝ)) w + ε*cubic w from rfl,
    Newton.form_affine Newton.smooth_one hh]
  have hb : -C ≤ Newton.form cubic u.val v.val v.val := by
    have h : ‖Q (u,v)‖ ≤ C := hC ⟨(u,v),mem_univ _,rfl⟩
    exact (abs_le.mp (by simpa only [Real.norm_eq_abs] using h : |Q (u,v)| ≤ C)).1
  have h₁ : Newton.form (fun _ : Ambient 2 => (1:ℝ)) u.val v.val v.val = 1 := by
    simp [Newton.form]
  rw [h₁]
  linarith [mul_le_mul_of_nonneg_left hb hε.1.le]

variable {ε x y : ℝ}

theorem coordinates (u v : Ambient 2) :
    ⟪u,v⟫ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_succ, mul_comm, add_assoc]

theorem sum_sq (u : Directions 2) : u.val 0 ^ 2 + u.val 1 ^ 2 + u.val 2 ^ 2 = 1 := by
  have h := coordinates u.val u.val
  rw [real_inner_self_eq_norm_sq,norm_dir,one_pow] at h
  simpa only [sq] using h.symm

theorem e_inner (y : ℝ) (u : Ambient 2) :
    ⟪e y, u⟫ = Real.cos y * u 0 + Real.sin y * u 1 := by
  simp [coordinates, e]

theorem norm_e (y : ℝ) : ‖e y‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← real_inner_self_eq_norm_sq, e_inner]
  simpa [e, sq, add_comm] using Real.sin_sq_add_cos_sq y

theorem deficit_bound (hε : Small ε) (x y : ℝ) (u : Directions 2) :
    (R+x-2*ε)*(1-⟪e y,u.val⟫) ≤ deficit ε x y u := by
  have hu := sum_sq u
  have ha : u.val 1 ≤ 1 := by nlinarith [sq_nonneg (u.val 0),sq_nonneg (u.val 2)]
  have hb : u.val 2 ^ 2 ≤ 2*(1-⟪e y,u.val⟫) := by
    rw [e_inner]
    nlinarith [Real.sin_sq_add_cos_sq y, sq_nonneg (u.val 0 - Real.cos y),
      sq_nonneg (u.val 1 - Real.sin y)]
  have hc := (mul_le_mul_of_nonneg_right ha (sq_nonneg (u.val 2))).trans
    (by simpa only [one_mul] using hb : 1 * u.val 2 ^ 2 ≤ _)
  unfold deficit cubic
  linarith [mul_le_mul_of_nonneg_left hc hε.nonneg]

theorem Hp_upper (ε x y : ℝ) (u : Directions 2) :
    Hp ε x y u = 1 + (R+x) - deficit ε x y u := by
  simp only [Hp, H, Hext, ContinuousMap.coe_mk, deficit, real_inner_smul_left]
  ring

theorem Hp_lower (ε x y : ℝ) (u : Directions 2) :
    Hp ε x y (opposite u) = 1 - (R+x) + deficit ε x y u := by
  simp only [Hp, H, Hext, ContinuousMap.coe_mk, deficit, real_inner_smul_left, opposite,
    inner_neg_right, cubic, PiLp.neg_apply]
  ring

theorem Hp_bounds (hε : Small ε) (hx : 0 ≤ x) (y : ℝ) (u : Directions 2) :
    Hp ε x y u ∈ Icc (1-(R+x)) (1+(R+x)) := by
  have hd (w : Directions 2) : 0 ≤ deficit ε x y w := by
    have hr : ⟪e y,w.val⟫ ≤ 1 := by
      simpa only [norm_e, norm_dir, one_mul] using real_inner_le_norm (e y) w.val
    exact (mul_nonneg (by linarith [hε.lt]) (sub_nonneg.mpr hr)).trans (deficit_bound hε x y w)
  constructor
  · have hh := Hp_lower ε x y (opposite u)
    rw [show opposite (opposite u) = u by ext; simp [opposite]] at hh
    linarith [hd (opposite u)]
  · rw [Hp_upper]
    exact sub_le_self _ (hd _)

theorem surface (hε : Small ε) (hx : x ∈ Icc 0 R) (y : ℝ) :
    ∃ M : Surface 2, M.h = Hp ε x y ∧ M.σ = g ε := by
  let c := (R+x) • e y
  let L : Ambient 2 → ℝ := fun u => Hext ε u + ⟪c, u⟫
  have hh : Newton.Smooth (Hext ε) := fun _ => (Hext_smooth ε).contDiffAt
  have hl : Newton.Smooth L := fun u => (hh u).add (contDiffAt_const.inner ℝ contDiffAt_id)
  have hd (u : Directions 2) : data L u.val ∈ rootDomain 2 := by
    refine ⟨norm_ne_zero_iff.mp ((norm_dir u).trans_ne one_ne_zero), ?_, fun v hv => ?_⟩
    · change 0 < Hp ε x y u
      exact lt_of_lt_of_le (by unfold R at *; linarith [hx.2] : 0 < 1-(R+x))
        (Hp_bounds hε hx.1 y u).1
    change ⟪u.val,v.val⟫ = 0 at hv
    change 0 < ⟪v.val,(Short.state L u.val).2.2 v.val⟫
    rw [Short.state_form _ _ _ _ hv hv, Newton.form_add_linear hh]
    exact hε.form u v
  obtain ⟨M,hM⟩ := Scalar.model hl hd
  refine ⟨M,ContinuousMap.ext (fun u => (hM u).1),ContinuousMap.ext (fun u => ?_)⟩
  have hr : PrincipalRadii (fun v => L v.val) u (M.radii u) := by
    rw [show (fun v : Directions 2 => L v.val) = ⇑M.h from funext (fun v => (hM v).1.symm)]
    exact M.principal u
  rw [← M.density, ← Newton.density_eq 2 hl hr, Newton.density_add_linear 2 hh]
  rfl

theorem g_pos (hε : Small ε) (u : Directions 2) : 0 < g ε u := by
  obtain ⟨M,_,hM⟩ := surface hε (by norm_num [R] : (0:ℝ) ∈ Icc 0 R) 0
  rw [← hM, ← M.density]
  exact pk_pos le_rfl (M.principal u).1

theorem f_apply (hε : Small ε) (u : Directions 2) : f ε u = 1 / g ε u := by
  rw [f, dite_eq_left (g_pos hε)]
  rfl

theorem f_pos (hε : Small ε) (u : Directions 2) : 0 < f ε u := by
  rw [f_apply hε]
  exact one_div_pos.mpr (g_pos hε u)

theorem f_smooth (hε : Small ε) : Paper.Smooth (f ε) := by
  intro u
  refine ⟨fun w => 1 / Newton.ambientDensity 2 (Hext ε) w,
    contDiffAt_const.div (gext_smooth ε).contDiffAt ?_, Eventually.of_forall fun v => ?_⟩
  · rw [Newton.ambientDensity_dir]
    exact (g_pos hε u).ne'
  · simp only [Newton.ambientDensity_dir, f_apply hε]
    rfl

end Orlicz.Counter
