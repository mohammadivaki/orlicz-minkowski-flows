import Orlicz.PrincipalBounds
import Orlicz.PrincipalTensor

/-! # The squared radial function in a fixed orthonormal basis -/

noncomputable section
open Set Filter Topology ConvexBody
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical ChristoffelMinkowski.Homotopy

namespace Orlicz
variable {n : ℕ}

namespace Surface
variable (M : Surface n) {p z : Ambient n}

theorem extend_support : Spherical.extend M.h = M.K.innerSupportFun := by
  funext w
  by_cases hw : w = 0
  · simp [hw, Spherical.extend, innerSupportFun_zero]
  rw [Spherical.extend, dite_eq_right hw]
  change ‖w‖ * M.K.innerSupportFun (‖w‖⁻¹ • w) = _
  rw [← innerSupportFun_smul_of_nonneg _ _ (norm_nonneg _), smul_inv_smul₀
    (norm_ne_zero_iff.mpr hw)]

theorem smooth_off (hz : z ≠ 0) : ContDiffAt ℝ ∞ (Spherical.extend M.h) z := by
  rw [M.extend_support]
  exact M.smooth.contDiffAt (isOpen_compl_singleton.mem_nhds hz)

/-- Differentiate the supporting inequality at equality. -/
theorem derivative_contact (hz : z ≠ 0) (hp : p ∈ M.K)
    (he : ⟪p,z⟫ = M.K.innerSupportFun z) (v : Ambient n) :
    fderiv ℝ (Spherical.extend M.h) z v = ⟪p,v⟫ := by
  have hm : IsLocalMin (fun t : ℝ => Spherical.extend M.h (z + t • v) - ⟪p,z + t • v⟫) 0 := by
    apply Eventually.of_forall
    intro t
    dsimp only
    rw [M.extend_support, zero_smul, add_zero, he, sub_self]
    exact sub_nonneg.mpr (inner_le_innerSupportFun _ hp)
  have hc : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add z
  simpa [sub_eq_zero] using hm.hasDerivAt_eq_zero
    ((Newton.along (M.smooth_off hz) v).sub ((hasDerivAt_const (0 : ℝ) p).inner ℝ hc))

theorem euler_extend (hz : z ≠ 0) :
    fderiv ℝ (Spherical.extend M.h) z z = Spherical.extend M.h z := by
  obtain ⟨p,hp,he⟩ := M.K.exists_mem_inner_eq_innerSupportFun z
  exact (M.derivative_contact hz hp he z).trans (he.trans (congrFun M.extend_support z).symm)

end Surface

namespace Path
variable (X : Path n)

/-- Component of the position vector in the fixed ambient direction w. -/
def component (w : Ambient n) (y : X.Points) :=
  fderiv ℝ (Spherical.extend (X.h y.1.val)) y.2.val w

theorem component_contact (x : X.Points) {p : Ambient n} (hp : p ∈ (X.M x.1.val).K)
    (he : ⟪p,x.2.val⟫ = X.height x) (w : Ambient n) :
    X.component w x = ⟪p,w⟫ :=
  (X.M x.1.val).derivative_contact (norm_ne_zero_iff.mp
    ((norm_dir x.2).trans_ne one_ne_zero)) hp he w

theorem component_normal (x : X.Points) :
    X.component x.2.val x = X.height x := by
  obtain ⟨p,hp,he⟩ := (X.M x.1.val).K.exists_mem_inner_eq_innerSupportFun x.2.val
  exact (X.component_contact x hp he _).trans he

theorem component_axis (x : X.Points) (i : Fin n) :
    X.component (X.axis x i).val x = X.frame.G X.height x i := by
  obtain ⟨p,hp,he⟩ := (X.M x.1.val).K.exists_mem_inner_eq_innerSupportFun x.2.val
  exact (X.component_contact x hp he _).trans (X.frame_contact x hp he i).symm

theorem frame_parseval (x : X.Points) (p : Ambient n) :
    ⟪p,x.2.val⟫ ^ 2 + (∑ i, ⟪p,(X.axis x i).val⟫ ^ 2) = ‖p‖ ^ 2 := by
  have h := congrArg (fun z : Ambient n => ⟪p,z⟫) ((X.axis_frame x).expansion p)
  simp only [inner_sum, real_inner_smul_right, Newton.project, inner_sub_right,
    real_inner_self_eq_norm_sq, real_inner_comm p x.2.val,
    show ∀ i, ⟪(X.axis x i).val,p⟫ = ⟪p,(X.axis x i).val⟫ from fun _ => real_inner_comm _ _] at h
  simp only [sq] at h ⊢
  linarith only [h]

/-- Hold the principal basis at x fixed as the point y varies. -/
theorem radius_components (x : X.Points) :
    X.frame.R X.height = fun y =>
      ((X.component x.2.val y) ^ 2 + ∑ j, (X.component (X.axis x j).val y) ^ 2) / 2 := by
  funext y
  obtain ⟨p,hp,he⟩ := (X.M y.1.val).K.exists_mem_inner_eq_innerSupportFun y.2.val
  simp_rw [fun w => X.component_contact y hp he w]
  rw [X.frame_parseval, ← X.frame_radius_sq y hp he]
  ring

end Path
end Orlicz
