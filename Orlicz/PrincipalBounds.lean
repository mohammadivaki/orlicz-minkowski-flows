import Orlicz.PrincipalFrame

/-! # The radial function and the prescribed density in a principal frame -/

noncomputable section
open Set Filter Topology ConvexBody
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical ChristoffelMinkowski.Homotopy

namespace Orlicz.Path
variable {n : ℕ} (X : Path n) {f : Profile n}

/-- Tangential components of a support point. -/
theorem frame_contact (x : X.Points) {p : Ambient n} (hp : p ∈ (X.M x.1.val).K)
    (he : ⟪p, x.2.val⟫ = X.height x) (i : Fin n) :
    X.frame.G X.height x i = ⟪p, (X.axis x i).val⟫ := by
  let c := circle x.2 (X.axis x i) (X.axis_normal x i)
  have hc : HasDerivAt (fun t => (c t).val) (X.axis x i).val 0 := by
    simpa using! (((Real.hasDerivAt_cos 0).smul_const x.2.val).add
      ((Real.hasDerivAt_sin 0).smul_const (X.axis x i).val))
  obtain ⟨d, hd, _⟩ :=
    ((X.M x.1.val).principal x.2).2.choose_spec (X.axis x i) (X.axis_normal x i)
  have hm : IsLocalMin (fun t => X.h x.1.val (c t) - ⟪p, (c t).val⟫) 0 := by
    apply Eventually.of_forall
    intro t
    dsimp only
    rw [show c 0 = x.2 by ext; simp [c, circle], he, show X.h x.1.val x.2 = X.height x from rfl,
      sub_self]
    exact sub_nonneg.mpr (inner_le_innerSupportFun _ hp)
  change deriv (fun t => X.h x.1.val (c t)) 0 = _
  rw [hd.self_of_nhds.deriv]
  simpa [sub_eq_zero] using hm.hasDerivAt_eq_zero
    (hd.self_of_nhds.sub ((hasDerivAt_const (0 : ℝ) p).inner ℝ hc))

/-- The normal and tangential coordinates yield h² + |∇h|² = |p|². -/
theorem frame_radius_sq (x : X.Points) {p : Ambient n} (hp : p ∈ (X.M x.1.val).K)
    (he : ⟪p, x.2.val⟫ = X.height x) : 2 * X.frame.R X.height x = ‖p‖ ^ 2 := by
  let w : Tangent x.2 := ⟨p - X.height x • x.2.val,
    Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (by
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        norm_dir, one_pow, mul_one, real_inner_comm p x.2.val, he, sub_self])⟩
  have hw (i) : X.frame.G X.height x i = ⟪X.basis x i, w⟫ := by
    rw [X.frame_contact x hp he i]
    change ⟪p, (X.axis x i).val⟫ =
      ⟪(X.axis x i).val, p - X.height x • x.2.val⟫
    rw [real_inner_comm _ (X.axis x i).val, inner_sub_left, real_inner_smul_left,
      X.axis_normal, mul_zero, sub_zero]
  unfold Regularity.Frame.R
  simp_rw [hw]
  rw [(X.basis x).sum_sq_inner_right]
  change 2 * ((X.height x ^ 2 + ‖p - X.height x • x.2.val‖ ^ 2) / 2) = _
  rw [norm_sub_sq_real, norm_smul, norm_dir, mul_one, Real.norm_eq_abs, sq_abs,
    real_inner_smul_right, he]
  ring

theorem frame_radial (x : X.Points) :
    ∃ y, 2 * X.frame.R X.height x ≤ (X.height y)^2 := by
  obtain ⟨p, hp, he⟩ := (X.M x.1.val).K.exists_mem_inner_eq_innerSupportFun x.2.val
  have hn : p ≠ 0 := by
    intro hz
    rw [hz, inner_zero_left] at he
    exact ((X.M x.1.val).pos x.2).ne he
  refine ⟨(x.1, dir p hn), (X.frame_radius_sq x hp he).le.trans
    (pow_le_pow_left₀ (norm_nonneg p) ?_ 2)⟩
  have he' : ⟪p, (dir p hn).val⟫ = ‖p‖ := by
    conv => lhs; lhs; rw [← dir_eq p hn]
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, norm_dir, one_pow, mul_one]
  exact he'.ge.trans (inner_le_innerSupportFun _ hp)

/-- The first derivative along the principal great circle. -/
theorem frame_G_radial (hf : Paper.Smooth f) (x : X.Points) (i : Fin n) :
    X.frame.G (fun z => f z.2) x i =
      fderiv ℝ (Paper.radial f) x.2.val (X.axis x i).val := by
  let c := circle x.2 (X.axis x i) (X.axis_normal x i)
  have hc : HasDerivAt (fun t => (c t).val) (X.axis x i).val 0 := by
    simpa using! (((Real.hasDerivAt_cos 0).smul_const x.2.val).add
      ((Real.hasDerivAt_sin 0).smul_const (X.axis x i).val))
  have he : c 0 = x.2 := by ext; simp [c, circle]
  have hg := Paper.smooth_iff.mp hf (c 0)
  have hh := ((hg.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hc).deriv
  change deriv (fun t => f (c t)) 0 = _
  simpa only [Function.comp_def, Paper.radial_val, he] using hh

/-- The acceleration of the principal great circle is the inward unit normal. -/
theorem frame_H_radial (hf : Paper.Smooth f) (x : X.Points) (i : Fin n) :
    X.frame.H (fun z => f z.2) x i =
      fderiv ℝ (fderiv ℝ (Paper.radial f)) x.2.val (X.axis x i).val (X.axis x i).val -
        fderiv ℝ (Paper.radial f) x.2.val x.2.val := by
  have hh := Paper.radius_eq (WeakLimit.hasRadius_ambient x.2 (X.axis x i)
    (X.axis_normal x i) (Paper.smooth_iff.mp hf x.2))
  simp only [Paper.radius, Paper.radial_val, WeakLimit.radius, add_left_inj] at hh
  exact hh

private theorem uniform_image {S : Type} [TopologicalSpace S] [CompactSpace S]
    {g : S → ℝ} (hg : Continuous g) (j : X.Points → S) :
    Regularity.Uniform (fun x => g (j x)) := by
  obtain ⟨b, hb⟩ := isCompact_univ.bddAbove_image hg.abs.continuousOn
  exact ⟨max b 1, zero_lt_one.trans_le (le_max_right _ _),
    fun x => (hb ⟨j x, mem_univ _, rfl⟩).trans (le_max_left _ _)⟩

theorem frame_bounded (hf : Paper.Smooth f) (hp : ∀ u, 0 < f u) :
    Regularity.Uniform (fun x : X.Points => f x.2) ∧
    Regularity.Uniform (fun x : X.Points => (f x.2)⁻¹) ∧
    ∀ i, Regularity.Uniform (fun x => X.frame.G (fun z => f z.2) x i) ∧
      Regularity.Uniform (fun x => X.frame.H (fun z => f z.2) x i) := by
  refine ⟨X.uniform_image f.continuous Prod.snd,
    X.uniform_image (f.continuous.inv₀ (fun u => (hp u).ne')) Prod.snd, ?_⟩
  let g := Paper.radial f
  have hg : ∀ u : Directions n, ContDiffAt ℝ ∞ g u.val := Paper.smooth_iff.mp hf
  have hc : Continuous (fun u : Directions n => fderiv ℝ g u.val) := by
    apply continuous_iff_continuousAt.mpr
    intro u
    exact ((hg u).fderiv_right (m := ∞) (by simp)).continuousAt.comp
      (f := Subtype.val) continuous_subtypeVal.continuousAt
  have hc₂ : Continuous (fun u : Directions n => fderiv ℝ (fderiv ℝ g) u.val) := by
    apply continuous_iff_continuousAt.mpr
    intro u
    exact (((hg u).fderiv_right (m := ∞) (by simp)).fderiv_right
      (m := ∞) (by simp)).continuousAt.comp (f := Subtype.val) continuous_subtypeVal.continuousAt
  have hG : Continuous (fun y : Directions n × Directions n =>
      fderiv ℝ g y.1.val y.2.val) :=
    (hc.comp continuous_fst).clm_apply (continuous_subtypeVal.comp continuous_snd)
  have hH : Continuous (fun y : Directions n × Directions n =>
      fderiv ℝ (fderiv ℝ g) y.1.val y.2.val y.2.val - fderiv ℝ g y.1.val y.1.val) :=
    (((hc₂.comp continuous_fst).clm_apply (continuous_subtypeVal.comp continuous_snd)).clm_apply
      (continuous_subtypeVal.comp continuous_snd)).sub
        ((hc.comp continuous_fst).clm_apply (continuous_subtypeVal.comp continuous_fst))
  intro i
  simp_rw [X.frame_G_radial hf, X.frame_H_radial hf]
  exact ⟨X.uniform_image hG (fun x => (x.2, X.axis x i)),
    X.uniform_image hH (fun x => (x.2, X.axis x i))⟩

end Orlicz.Path
