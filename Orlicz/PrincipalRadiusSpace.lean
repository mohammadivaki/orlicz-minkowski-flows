import Orlicz.PrincipalRadiusCoordinates

/-! # Spatial derivatives of the position vector in fixed directions -/

noncomputable section
open Set Filter Topology
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical ChristoffelMinkowski.Homotopy

namespace Orlicz
variable {n : ℕ}

namespace Surface
variable (M : Surface n) {z : Ambient n}

/-- Differentiate Euler's identity in an arbitrary direction. -/
theorem hess_normal (hz : z ≠ 0) (v : Ambient n) :
    fderiv ℝ (fderiv ℝ (Spherical.extend M.h)) z v z = 0 := by
  let g := Spherical.extend M.h
  have he : (fun y => fderiv ℝ g y y) =ᶠ[𝓝 z] g :=
    (eventually_ne_nhds hz).mono fun _ hy => M.euler_extend hy
  have hd := ((M.smooth_off hz).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hh := DFunLike.congr_fun
    ((hd.hasFDerivAt.clm_apply (hasFDerivAt_id z)).fderiv.symm.trans (he.fderiv_eq (𝕜 := ℝ))) v
  simpa [g] using hh

theorem hess_radial (hz : z ≠ 0) (v : Ambient n) :
    fderiv ℝ (fderiv ℝ (Spherical.extend M.h)) z z v = 0 :=
  ((M.smooth_off hz).isSymmSndFDerivAt (by simp) z v).trans (M.hess_normal hz v)

theorem third_normal (hz : z ≠ 0) (v : Ambient n) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ (Spherical.extend M.h))) z v v z =
      -fderiv ℝ (fderiv ℝ (Spherical.extend M.h)) z v v := by
  let g := Spherical.extend M.h
  have he : (fun y => fderiv ℝ (fderiv ℝ g) y v y) =ᶠ[𝓝 z] fun _ => (0 : ℝ) :=
    (eventually_ne_nhds hz).mono fun _ hy => M.hess_normal hy v
  have hd := ((M.smooth_off hz).fderiv_right (m := ∞) (by simp)).fderiv_right
    (m := ∞) (by simp)
  have h := (((hd.differentiableAt (by simp)).hasFDerivAt.clm_apply
    (hasFDerivAt_const v z)).clm_apply (hasFDerivAt_id z)).fderiv
  have hh := DFunLike.congr_fun (h.symm.trans (he.fderiv_eq (𝕜 := ℝ))) v
  apply eq_neg_of_add_eq_zero_left
  simpa [g, add_comm] using hh

end Surface

namespace Path
variable (X : Path n) (x : X.Points) (i j : Fin n)

set_option maxHeartbeats 600000 in
private theorem component_space (w : Ambient n) :
    let g := Spherical.extend (X.h x.1.val)
    let v := (X.axis x i).val
    X.frame.G (X.component w) x i = fderiv ℝ (fderiv ℝ g) x.2.val v w ∧
    X.frame.H (X.component w) x i = fderiv ℝ (fderiv ℝ (fderiv ℝ g)) x.2.val v v w := by
  intro g v
  let c := circle x.2 (X.axis x i) (X.axis_normal x i)
  let a := fun t => -Real.sin t • x.2.val + Real.cos t • v
  have hc (t) : HasDerivAt (fun z => (c z).val) (a t) t :=
    ((Real.hasDerivAt_cos t).smul_const x.2.val).add ((Real.hasDerivAt_sin t).smul_const v)
  have hc₀ : c 0 = x.2 := by ext; simp [c, circle]
  have ha₀ : a 0 = v := by simp [a]
  have ha : HasDerivAt a (-x.2.val) 0 := by
    simpa [a] using! (((Real.hasDerivAt_sin 0).neg.smul_const x.2.val).add
      ((Real.hasDerivAt_cos 0).smul_const v))
  have hg (t) : ContDiffAt ℝ ∞ (fderiv ℝ g) (c t).val :=
    ((X.M x.1.val).extend_smooth (c t)).fderiv_right (by simp)
  have he : deriv (fun z => X.component w (X.geodesic x i z)) =
      fun z => fderiv ℝ (fderiv ℝ g) (c z).val (a z) w := by
    funext z
    have hh := (((hg z).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (f := fun t => (c t).val) z
      (hc z)).clm_apply (hasDerivAt_const z w)
    simpa only [map_zero, zero_add, add_zero, Function.comp_apply] using! hh.deriv
  have hd := ((hg 0).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hh := ((hd.hasFDerivAt.comp_hasDerivAt (f := fun t => (c t).val) 0 (hc 0)).clm_apply ha).clm_apply
    (hasDerivAt_const 0 w)
  have hx : x.2.val ≠ 0 := norm_ne_zero_iff.mp ((norm_dir x.2).trans_ne one_ne_zero)
  have hr : fderiv ℝ (fderiv ℝ g) x.2.val x.2.val w = 0 :=
    (X.M x.1.val).hess_radial hx w
  change deriv (fun z => X.component w (X.geodesic x i z)) 0 = _ ∧
    deriv (deriv (fun z => X.component w (X.geodesic x i z))) 0 = _
  rw [he]
  refine ⟨by simp only [hc₀, ha₀], ?_⟩
  simpa only [map_zero, zero_add, add_zero, Function.comp_def, hc₀, ha₀, map_neg, add_apply, neg_apply,
    hr, neg_zero] using! hh.deriv

private theorem component_hessian :
    fderiv ℝ (fderiv ℝ (Spherical.extend (X.h x.1.val))) x.2.val
      (X.axis x i).val (X.axis x j).val = if j = i then X.r x j else 0 := by
  have hx : x.2.val ≠ 0 := norm_ne_zero_iff.mp ((norm_dir x.2).trans_ne one_ne_zero)
  have hh := congrFun (congrFun (X.axis_diag x) j) i
  simp only [Matrix.of_apply, Matrix.diagonal_apply, Newton.form,
    (X.M x.1.val).euler_extend hx, sub_self, zero_mul, add_zero] at hh
  exact hh

theorem component_G_normal : X.frame.G (X.component x.2.val) x i = 0 := by
  rw [(X.component_space x i _).1]
  exact (X.M x.1.val).hess_normal (norm_ne_zero_iff.mp
    ((norm_dir x.2).trans_ne one_ne_zero)) _

theorem component_G_axis : X.frame.G (X.component (X.axis x j).val) x i =
    if j = i then X.r x j else 0 :=
  (X.component_space x i _).1.trans (X.component_hessian x i j)

theorem component_H_normal : X.frame.H (X.component x.2.val) x i = -X.r x i := by
  rw [(X.component_space x i _).2]
  have hx : x.2.val ≠ 0 := norm_ne_zero_iff.mp ((norm_dir x.2).trans_ne one_ne_zero)
  exact ((X.M x.1.val).third_normal hx _).trans (by rw [X.component_hessian x i i, ite_eq_left rfl])

theorem component_H_axis : X.frame.H (X.component (X.axis x j).val) x i = X.A x j i i := by
  rw [(X.component_space x i _).2, X.A_codazzi, A, Newton.third]
  have hx : x.2.val ≠ 0 := norm_ne_zero_iff.mp ((norm_dir x.2).trans_ne one_ne_zero)
  simp only [Path.h, (X.M x.1.val).hess_radial hx, (X.M x.1.val).hess_normal hx, mul_zero,
    sub_zero]

end Path
end Orlicz
