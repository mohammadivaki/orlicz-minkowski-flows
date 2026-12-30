import Orlicz.ChristoffelPolar

/-! # The matrix of principal curvatures in polar coordinates -/

noncomputable section

open Set Filter Topology
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open ParabolicCurvature ParabolicCurvature.Analysis ParabolicCurvature.Evolution

namespace Orlicz.Christoffel

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000

variable {n k : ℕ} {a b p t T : ℝ} {F : (Fin n → ℝ) → ℝ}
    {f : Ambient n → ℝ} {P : Point n → ℝ} {u : ℝ → Ambient n → ℝ}

open Short (projection Endomorphism)
open Polar
namespace PolarFlow
variable {z : Point n}
set_option maxHeartbeats 1500000

open DualSupport (Strict ray)
open Continuation (directionOf)
variable {s : Ambient n → ℝ} {y : Directions n}

theorem domain (hs : Strict s) (y : Directions n) : data s y.val ∈ rootDomain n :=
  ⟨norm_ne_zero_iff.mp ((unit_norm y).trans_ne one_ne_zero),hs.jet y⟩

theorem point (s : Ambient n → ℝ) (y : Directions n) :
    position (data s y.val) = LabelFlow.inverseGauss s y.val := by
  rw [position_data,LabelFlow.inverseGauss]
  change _ + Analysis.slope s y.val = _
  rw [Analysis.slope,Short.projection_apply,Short.raiseL_apply,Newton.project,Newton.raise_inner]
  have he : Newton.raise (fderiv ℝ s y.val) =
      (InnerProductSpace.toDual ℝ (Ambient n)).symm (fderiv ℝ s y.val) := by
    apply ext_inner_right ℝ
    intro v
    rw [real_inner_comm,Newton.raise_inner,InnerProductSpace.toDual_symm_apply]
  rw [he]

theorem involution (hs : Strict s) (hr : ∀ v, s v = s (directionOf v).val) :
    DualSupport.dual (DualSupport.dual s) = s := by
  funext v
  let w := directionOf v
  rw [DualSupport.radial,hr]
  have he := hs.dual_strict.value (ray s w)
  rw [hs.reverse,hs.position,norm_smul,unit_norm,mul_one,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (hs.pos w)),inv_inv] at he
  exact he

theorem axes {r : Fin n → ℝ} (hr : Radii (data s y.val) r) :
    ∃ e : Fin n → Ambient n, Newton.Frame y.val e ∧
      ∀ i, (Short.state s y.val).2.2 (e i) = r i • e i := by
  obtain ⟨e,he,hv⟩ := shape_expansion hr
  refine ⟨e,he,fun i => ?_⟩
  change (data s y.val).1.2.2 (e i) = _
  rw [hv]
  simp [he.orth,ite_mul]

theorem reciprocal (hs : Strict s) (hR : ∀ v, s v = s (directionOf v).val)
    {r : ℝ} (hr : 0 < r) {v : Ambient n} (hv : ⟪(ray s y).val,v⟫ = 0)
    (he : (Short.state (DualSupport.dual s) (ray s y).val).2.2 v = r • v) :
    (shape (data s y.val)).1.2.2 v = r⁻¹ • v := by
  have hc := hs.dual_strict.composition (ray s y) hv
  rw [hs.reverse,involution hs hR,he,map_smul,map_smul,map_smul,smul_comm] at hc
  have hx : x (data s y.val) = (ray s y).val := by rw [x,point,hs.angle]
  have hh : h (data s y.val) = DualSupport.dual s (ray s y).val := by rw [h,point,hs.value]
  have hy : unitNormal (data s y.val) = y.val := by
    change ‖y.val‖⁻¹ • y.val = y.val
    rw [unit_norm,inv_one,one_smul]
  have hp : projection (ray s y).val v = v := by
    rw [Short.projection_apply,Newton.project,hv,zero_smul,sub_zero]
  have hq (w : Ambient n) : projection y.val ((Short.state s y.val).2.2 w) =
      (Short.state s y.val).2.2 w := by
    rw [Short.projection_apply,Newton.project,DualSupport.tangent_state,zero_smul,sub_zero]
  change formMap (x (data s y.val)) (unitNormal (data s y.val)) (s y.val)
      (h (data s y.val)) (Short.state s y.val).2.2 v = _
  rw [hx,hy,hh]
  simp only [formMap,smul_apply,ContinuousLinearMap.comp_apply,hp,hq]
  rw [mul_comm]
  exact ((inv_smul_eq_iff₀ hr.ne').mpr hc.symm).symm

theorem spectral (hn : 0 < n) (H : Assumption51 F)
    (hs : Strict s) (hR : ∀ v, s v = s (directionOf v).val)
    {r : Fin n → ℝ} (hr : Radii (data (DualSupport.dual s) (ray s y).val) r) :
    evalShape (inverseCurvature (normalized F)) (shape (data s y.val)) =
      (normalized F r)⁻¹ := by
  obtain ⟨e,he,hv⟩ := axes hr
  have hx : x (data s y.val) = (ray s y).val := by rw [x,point,hs.angle]
  have hu : unitNormal (shape (data s y.val)) = (ray s y).val := by
    change ‖x (data s y.val)‖⁻¹ • x (data s y.val) = _
    rw [hx,unit_norm,inv_one,one_smul]
  have hq (i) := reciprocal hs hR (hr.1 i) (he.normal i) (hv i)
  apply dual_curvature_value (structure_normalized H hn) (shape_mem (domain hs y)) hr.1
    (e:=e) (by rw [hu]; exact he)
  ext i j
  by_cases hij : i = j
  · subst j
    simp [compression,hq,real_inner_smul_right,he.orth]
  · simp [compression,hq,real_inner_smul_right,he.orth,hij,Ne.symm hij]

end PolarFlow

end Orlicz.Christoffel
