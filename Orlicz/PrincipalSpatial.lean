import Orlicz.PrincipalCommutation
import Orlicz.PrincipalHessian
import Orlicz.PrincipalSquaredHessian

/-! # Spatial derivatives of the determinant and of the squared norm
of the Weingarten map in the prescribed principal frame -/

noncomputable section

open Set Filter Topology MeasureTheory ConvexBody
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace Orlicz

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 850000

variable {n : ℕ}

open Homotopy

open Regularity GuanMa.Inverse
namespace Path

variable (X : Path n) (x : X.Points) (j : Fin n)

theorem matrix_det (t : ℝ) :
    (X.supportMatrix x j t).det = X.det (X.geodesic x j t) :=
  (X.matrix_values x j t).1

theorem matrix_norm (t : ℝ) :
    (∑ i, ∑ k, ((X.supportMatrix x j)⁻¹ t i k)^2) = W X.r (X.geodesic x j t) :=
  (X.matrix_values x j t).2

theorem matrix_det_ne (t : ℝ) : (X.supportMatrix x j t).det ≠ 0 := by
  rw [X.matrix_det]
  let y := X.geodesic x j t
  change (X.M y.1.val).curvature y.2 ≠ 0
  rw [← (X.M y.1.val).density,pk_top]
  exact (Finset.prod_pos fun i _ => ((X.M y.1.val).principal y.2).1 i).ne'

theorem matrix_second (i : Fin n) : second (X.supportMatrix x j) i i = X.B x j i := rfl

theorem detGrad : X.frame.G X.det x j = X.det x * ∑ i, κ X.r x i * X.A x j i i := by
  have hd := (Principal.determinant_time (X.matrix_smooth x j)
    ((X.M x.1.val).principal x.2).1 (X.matrix_zero x j)).deriv
  simp only [X.matrix_det,principal_geodesic_zero,X.matrix_first] at hd
  exact hd

theorem detHess : X.frame.H (fun z => Real.log (X.det z)) x j =
    (∑ i, κ X.r x i * (X.B x i j + X.r x i - X.r x j)) -
    ∑ i, ∑ k, κ X.r x i * κ X.r x k * (X.A x j i k)^2 := by
  have hd := Principal.log_hessian (X.matrix_smooth_at x j) (X.matrix_det_ne x j)
    ((X.M x.1.val).principal x.2).1 (X.matrix_zero x j) (X.matrix_symm x j)
  simp only [X.matrix_det,X.matrix_first,X.matrix_second] at hd
  simp only [← X.B_commute]
  exact hd

theorem normGrad : X.frame.G (W X.r) x j = -2 * ∑ i, (κ X.r x i)^3 * X.A x j i i := by
  have hd := (Principal.squared_time (X.matrix_smooth x j)
    ((X.M x.1.val).principal x.2).1 (X.matrix_zero x j)).deriv
  simp only [X.matrix_norm,X.matrix_first] at hd
  exact hd

theorem normHess : X.frame.H (W X.r) x j =
    ∑ i, (-2 * (κ X.r x i)^3 * X.B x j i +
      4 * (κ X.r x i)^3 * (∑ l, κ X.r x l * (X.A x j i l)^2) +
      2 * ∑ l, (κ X.r x i)^2 * (κ X.r x l)^2 * (X.A x j i l)^2) := by
  have hd := Principal.squared_hessian (X.matrix_smooth x j)
    ((X.M x.1.val).principal x.2).1 (X.matrix_zero x j) (X.matrix_symm x j)
  simp only [X.matrix_norm,X.matrix_first,X.matrix_second] at hd
  exact hd

end Path

end Orlicz
