import Orlicz.Area
import Orlicz.ChristoffelElementary

/-! # The initial support and the hypersurface of a strict support jet

We pass between the homogeneous support function and the local extensions
used for the scalar parabolic equation. They agree on the unit sphere.
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open ParabolicCurvature ParabolicCurvature.Analysis ParabolicCurvature.Evolution

namespace Orlicz.Scalar

variable {n : ℕ}

theorem support_smooth (M : Surface n) : Newton.Smooth M.K.innerSupportFun := by
  intro u
  have hn : u.val ≠ 0 := norm_ne_zero_iff.mp ((unit_norm u).trans_ne one_ne_zero)
  exact M.smooth.contDiffAt (isOpen_compl_singleton.mem_nhds hn)

/-- In an orthonormal frame of principal directions the shape data
are diagonal with the given principal radii. -/
theorem initial_radii (M : Surface n) (x : Directions n) :
    Radii (data M.K.innerSupportFun x.val) (M.radii x) := by
  obtain ⟨e,he,hf⟩ := Newton.principal_form (support_smooth M) (M.principal x)
  refine ⟨(M.principal x).1,e,he,?_⟩
  rw [← hf]
  funext i j
  exact Short.state_form M.K.innerSupportFun _ _ _ (he.normal i) (he.normal j)

theorem initial (M : Surface n) :
    Newton.Smooth M.K.innerSupportFun ∧
    ∀ x : Directions n, data M.K.innerSupportFun x.val ∈ rootDomain n := by
  have hs := support_smooth M
  refine ⟨hs,fun x => ⟨norm_ne_zero_iff.mp ((unit_norm x).trans_ne one_ne_zero),
    M.pos x,fun v hv => ?_⟩⟩
  change ⟪x.val,v.val⟫ = 0 at hv
  change 0 < ⟪v.val,(Short.state M.K.innerSupportFun x.val).2.2 v.val⟫
  rw [Short.state_form _ _ _ _ hv hv]
  have hf : Newton.form M.K.innerSupportFun x.val v.val v.val =
      WeakLimit.radius M.K.innerSupportFun x v.val := by
    rw [Newton.form,WeakLimit.radius,real_inner_self_eq_norm_sq,unit_norm,one_pow]
    ring
  obtain ⟨hp,e,he⟩ := M.principal x
  rw [hf,radius_unique (WeakLimit.hasRadius_ambient x v hv (hs x)) (he v hv)]
  have hn : tangentVector x v hv ≠ 0 := norm_ne_zero_iff.mp ((unit_norm v).trans_ne one_ne_zero)
  have hn' : ∃ i, ⟪e i,tangentVector x v hv⟫ ≠ 0 := by
    by_contra! h
    apply hn
    rw [← e.sum_repr' (tangentVector x v hv)]
    simp [h]
  obtain ⟨i,hi⟩ := hn'
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hp j).le (sq_nonneg _))
    ⟨i,Finset.mem_univ _,mul_pos (hp i) (sq_pos_of_ne_zero hi)⟩

open Introduction

/-- A smooth strict jet on the sphere defines a convex body containing
the origin in its interior. Its area density is continuous even at points
with repeated principal radii. -/
theorem model {s : Ambient n → ℝ} (hs : Newton.Smooth s)
    (h : ∀ x : Directions n, data s x.val ∈ rootDomain n) :
    ∃ M : Surface n, ∀ x : Directions n, M.h x = s x.val ∧ Radii (data s x.val) (M.radii x) := by
  obtain ⟨B,hB,hb⟩ := support_model hs (fun x => (h x).2)
  subst s
  have hp (x : Directions n) : PrincipalRadii (supp (supportBody B)) x (B.radii x) := by
    rw [show ⇑(supp (supportBody B)) = fun x => B.s x.val from funext (supportBody_sphere B hb)]
    exact ⟨hb x,B.principal x⟩
  let σ : Profile n := ⟨Area.density n (supportBody B),
    Area.continuous_density (supportBody_isC2Plus B hb) n⟩
  have hd (x : Directions n) : pk n (B.radii x) = σ x := by
    have he := Area.density_eq (K := supportBody B) le_rfl x (Newton.basis B x) (B.radii x)
      (by rw [supportBody_hessian B hb]; exact B.dGauss_eigen x)
    simpa [σ] using he.symm
  have hc : ContDiffOn ℝ ∞ (supportBody B).innerSupportFun {0}ᶜ := by
    rw [supportBody_homogeneous B hb]
    exact fun _ hx => (Cone.smooth B hx).contDiffWithinAt
  refine ⟨⟨supportBody B,supportBody_inside B,hc,?_,B.radii,hp,σ,hd⟩,fun x =>
    ⟨supportBody_sphere B hb x,data_radii B hb x⟩⟩
  exact fun x => (B.positive x).trans_eq (supportBody_sphere B hb x).symm

end Orlicz.Scalar
