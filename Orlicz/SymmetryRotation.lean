import Orlicz.Initial
import ChristoffelMinkowski.Comparison

/-! # Principal radii in rotated coordinates -/

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace Orlicz

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 600000

variable {n : ℕ} {a b t T : ℝ} {f : Profile n} {ϕ : ℝ → ℝ}
    {X : Path n} {μ : Measure (Directions n)} {G : Symmetry n}
    {u : Directions n} {M : Surface n} {R : Ambient n ≃ₗᵢ[ℝ] Ambient n}

open Newton (sphereIso)
open Homotopy

namespace Symmetry

def tangentIso (R : Ambient n ≃ₗᵢ[ℝ] Ambient n) (u : Directions n) :
    Tangent u ≃ₗᵢ[ℝ] Tangent (sphereIso R u) where
  toFun v := ⟨R v.val,Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    ((R.inner_map_map _ _).trans (Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.prop))⟩
  invFun v := ⟨R.symm v.val,Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (by
    rw [← R.inner_map_map,R.apply_symm_apply]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.prop)⟩
  left_inv v := Subtype.ext (R.symm_apply_apply _)
  right_inv v := Subtype.ext (R.apply_symm_apply _)
  map_add' v w := Subtype.ext (map_add R v.val w.val)
  map_smul' c v := Subtype.ext (map_smul R c v.val)
  norm_map' v := R.norm_map v.val

theorem principal (R : Ambient n ≃ₗᵢ[ℝ] Ambient n) {g : Directions n → ℝ}
    {r : Fin n → ℝ} (h : PrincipalRadii g (sphereIso R u) r) :
    PrincipalRadii (fun w => g (sphereIso R w)) u r := by
  obtain ⟨hr,e,he⟩ := h
  let L := tangentIso R u
  refine ⟨hr,e.map L.symm,fun v hv => ?_⟩
  have hw : ⟪(sphereIso R u).val,(sphereIso R v).val⟫ = 0 :=
    (R.inner_map_map _ _).trans hv
  have hi (i : Fin n) : ⟪e.map L.symm i,tangentVector u v hv⟫ =
      ⟪e i,tangentVector (sphereIso R u) (sphereIso R v) hw⟫ := by
    rw [OrthonormalBasis.map_apply,← L.inner_map_map,L.apply_symm_apply]
    rfl
  have hc (z : ℝ) : sphereIso R (circle u v hv z) =
      circle (sphereIso R u) (sphereIso R v) hw z := by
    apply Subtype.ext
    change R (Real.cos z • u.val + Real.sin z • v.val) =
      Real.cos z • R u.val + Real.sin z • R v.val
    rw [map_add,map_smul,map_smul]
  simp only [hi,HasRadius,hc]
  exact he _ hw

theorem density_at_contact (ha : 0 < a)
    (hd : ∀ w, M.h (sphereIso R w) ≤ a * M.h w)
    (he : M.h (sphereIso R u) = a * M.h u) :
    M.σ (sphereIso R u) ≤ a ^ n * M.σ u := by
  let L := fun i => a * M.radii u i
  let r := M.radii (sphereIso R u)
  have hc : ∀ w, M.h (sphereIso R w) - a * M.h w ≤ M.h (sphereIso R u) - a * M.h u := by
    rw [he,sub_self]
    exact fun w => sub_nonpos.mpr (hd w)
  have hr (i : Fin n) : r (Tuple.sort r i) ≤ L (Tuple.sort L i) := by
    have hh := (principal R (M.principal (sphereIso R u))).compare ((M.principal u).scale ha) hc i
    rw [he,sub_self,add_zero] at hh
    exact hh
  rw [← M.density,← M.density,← pk_scale,← pk_perm n r (Tuple.sort r),
    ← pk_perm n L (Tuple.sort L)]
  exact pk_mono _ (fun _ => ((M.principal _).1 _).le) hr

end Symmetry

end Orlicz
