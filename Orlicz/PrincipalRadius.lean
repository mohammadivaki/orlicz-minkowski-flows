import Orlicz.PrincipalRadiusCalculus
import Orlicz.PrincipalRadiusSpace
import Orlicz.PrincipalRadiusTime

/-! # Evolution and spatial derivatives of the squared radial function

At a given point we fix the normal and the principal directions. In that
basis the radial function squared is a sum of squares of components of the
position vector. Thus no derivative of a chosen eigenbasis is needed.
-/

noncomputable section
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace Orlicz.Path
variable {n : ℕ} {X : Path n}

theorem frame_sR (hs : X.SmoothTime) : X.frame.smooth (X.frame.R X.height) := by
  obtain ⟨u⟩ := directions_nonempty n
  let x : X.Points := (⟨0,X.start⟩,u)
  rw [X.radius_components x]
  exact (X.frame.norm_square (component_smooth hs x.2.val)
    (U := fun j => X.component (X.axis x j).val)
    (fun j => component_smooth hs (X.axis x j).val)).smooth

theorem frame_radiusTime (hs : X.SmoothTime) (x : X.Points) :
    X.frame.dt (X.frame.R X.height) x =
      X.height x * X.frame.dt X.height x +
        ∑ i, X.frame.G X.height x i * X.frame.G (X.frame.dt X.height) x i := by
  have hh := (X.frame.norm_square (component_smooth hs x.2.val)
    (U := fun j => X.component (X.axis x j).val)
    (fun j => component_smooth hs (X.axis x j).val)).time x
  rw [X.radius_components x]
  simpa only [X.component_normal x, X.component_axis x, X.component_time_normal x,
    component_time_axis hs x] using hh

theorem frame_radiusGrad (hs : X.SmoothTime) (x : X.Points) (i : Fin n) :
    X.frame.G (X.frame.R X.height) x i = X.r x i * X.frame.G X.height x i := by
  have hh := (X.frame.norm_square (component_smooth hs x.2.val)
    (U := fun j => X.component (X.axis x j).val)
    (fun j => component_smooth hs (X.axis x j).val)).grad x i
  rw [X.radius_components x, hh]
  simp only [X.component_G_normal, X.component_G_axis, X.component_axis, mul_zero,
    zero_add, mul_ite, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

theorem frame_radiusHess (hs : X.SmoothTime) (x : X.Points) (i : Fin n) :
    X.frame.H (X.frame.R X.height) x i =
      X.r x i * (X.r x i - X.height x) +
        ∑ j, X.frame.G X.height x j * X.A x j i i := by
  have hh := (X.frame.norm_square (component_smooth hs x.2.val)
    (U := fun j => X.component (X.axis x j).val)
    (fun j => component_smooth hs (X.axis x j).val)).hess x i
  rw [X.radius_components x, hh]
  simp only [X.component_normal, X.component_axis, X.component_G_normal, X.component_G_axis,
    X.component_H_normal, X.component_H_axis, ite_pow, zero_pow (by decide : 2 ≠ 0),
    zero_add, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

end Orlicz.Path
