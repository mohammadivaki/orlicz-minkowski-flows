import Orlicz.ChristoffelDualGeometry
import ParabolicCurvature.DualSupportFlow
import ChristoffelMinkowski.UniformDerivatives

/-! # The angular map of the polar body

We express the differential of the angular map in terms of the two-jet of
the support function. Its range over a compact subset of the admissible
jets is a compact set of invertible linear maps.
-/

noncomputable section

open Set Filter Topology Metric
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open ParabolicCurvature ParabolicCurvature.Analysis ParabolicCurvature.Evolution

namespace Orlicz.Scalar

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000

open Christoffel.PolarFlow
open Polar DualSupport
open Short (projection Endomorphism)

variable {n : ℕ} {z : Point n}

/-- On the tangent space this is the differential of the inverse Gauss map
followed by radial projection. The normal component accounts for the
one-homogeneous extension of the angular map. -/
def differential (z : Point n) : Endomorphism n :=
  (innerSL ℝ (unitNormal z)).smulRight (x z) +
    h z • (projection (x z)).comp ((projection (unitNormal z)).comp
      (z.1.2.2.comp (projection (unitNormal z))))

theorem differential_continuous (hz : z ∈ rootDomain n) :
    ContinuousAt differential z := by
  obtain ⟨_,hx,hh⟩ := shape_smooth hz
  have hy := normal_smooth hz.1
  have hm := proj_smooth hx
  have hl := proj_smooth hy
  have hA : ContDiffAt ℝ ∞ (fun w : Point n => w.1.2.2) z := by fun_prop
  have hu := hh.smul (hm.clm_comp (hl.clm_comp (hA.clm_comp hl)))
  let L := ContinuousLinearMap.smulRightL ℝ ℝ ℝ (Ambient n) (Ambient n)
  have he := (InnerProductSpace.toDual ℝ (Ambient n)).continuous.continuousAt.comp hy.continuousAt
  exact ((L.continuous.continuousAt.comp he).clm_apply hx.continuousAt).add hu.continuousAt

theorem differential_invertible (hz : z ∈ rootDomain n) :
    (differential z).IsInvertible := by
  have hap (v : Ambient n) : differential z v = ⟪unitNormal z,v⟫ • x z +
      h z • projection (x z) (projection (unitNormal z)
        (z.1.2.2 (projection (unitNormal z) v))) := rfl
  have hker (v : Ambient n) (ht : differential z v = 0) : v = 0 := by
    have ho := congrArg (fun w => ⟪x z,w⟫) ht
    rw [hap,inner_add_right,real_inner_smul_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,x_norm hz,one_pow,mul_one,Short.projection_apply,
      Newton.project_normal (x_norm hz),mul_zero,add_zero,inner_zero_right] at ho
    have hp : projection (unitNormal z) v = v := by
      rw [Short.projection_apply,Newton.project,ho,zero_smul,sub_zero]
    by_contra hv
    have hv' := (tangent_iff hz v).mp ho
    let e : Directions n := ⟨‖v‖⁻¹ • v,by simp [norm_smul,hv]⟩
    have he := hz.2.2 e (by simp [e,real_inner_smul_right,hv'])
    simp only [e,map_smul,real_inner_smul_left,real_inner_smul_right] at he
    have hw : 0 < ⟪v,z.1.2.2 v⟫ :=
      pos_of_mul_pos_right (pos_of_mul_pos_right he (by positivity)) (by positivity)
    have hk : projection (unitNormal z) (z.1.2.2 v) ≠ 0 := by
      intro hk
      have hh : ⟪v,projection (unitNormal z) (z.1.2.2 v)⟫ = ⟪v,z.1.2.2 v⟫ := by
        rw [projection_inner,hp]
      rw [hk,inner_zero_right] at hh
      exact hw.ne hh
    have hne := oblique_nonzero (xy_pos hz) hk (Newton.project_normal (y_norm hz) _)
    rw [hap,ho,hp,zero_smul,zero_add] at ht
    exact hne ((smul_eq_zero.mp ht).resolve_left (h_pos hz).ne')
  have hi : Function.Injective (differential z).toLinearMap := by
    intro v w he
    exact sub_eq_zero.mp (hker _ (by rw [map_sub]; exact sub_eq_zero.mpr he))
  have hb : Function.Bijective (differential z).toLinearMap :=
    ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩
  exact ⟨(LinearEquiv.ofBijective _ hb).toContinuousLinearEquiv,rfl⟩

theorem differential_eq {s : Ambient n → ℝ} (hs : Strict s) (y : Directions n) :
    fderiv ℝ (DualSupport.angular s) y.val = differential (data s y.val) := by
  have hx : x (data s y.val) = (ray s y).val := by
    rw [x,point,hs.angle]
  have hh : h (data s y.val) = dual s (ray s y).val := by
    rw [h,point,hs.value]
  have hy : unitNormal (data s y.val) = y.val := by
    change ‖y.val‖⁻¹ • y.val = _
    rw [unit_norm,inv_one,one_smul]
  have he (v : Ambient n) : projection y.val ((Short.state s y.val).2.2 v) =
      (Short.state s y.val).2.2 v := by
    rw [Short.projection_apply,Newton.project,tangent_state,zero_smul,sub_zero]
  ext v : 1
  rw [hs.derivative_angular,differential,hx,hh,hy]
  rw [← he (projection y.val v)]
  rfl

end Orlicz.Scalar
