import Orlicz.PrincipalMotion
noncomputable section
open Set Filter Topology MeasureTheory ConvexBody
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
namespace Orlicz
variable {n : ℕ}
variable {ϕ Φ : ℝ → ℝ} {μ : Measure (Directions n)} {f : Profile n}

open Regularity
namespace Path

/-- Jacobi's formula, the Codazzi identity and the covariant derivatives
in a principal frame. All derivatives refer to the curves in PrincipalFrame.
This is the geometric input for a smooth family of support functions. -/
structure Identities (X : Path n) where
  sσ : X.frame.smooth X.det
  sR : X.frame.smooth (X.frame.R X.height)
  sW : X.frame.smooth (W X.r)
  sv : X.frame.smooth (X.frame.dt X.height)
  radiusTime : ∀ x, X.frame.dt (X.frame.R X.height) x =
    X.height x * X.frame.dt X.height x + ∑ i, X.frame.G X.height x i * X.frame.G (X.frame.dt X.height) x i
  radiusGrad : ∀ x i, X.frame.G (X.frame.R X.height) x i = X.r x i * X.frame.G X.height x i
  detTime : ∀ x, X.frame.dt X.det x =
    X.det x * ∑ i, κ X.r x i * (X.frame.H (X.frame.dt X.height) x i + X.frame.dt X.height x)
  A : X.Points → Fin n → Fin n → Fin n → ℝ
  B : X.Points → Fin n → Fin n → ℝ
  codazzi : ∀ x i j k, A x i j k = A x j i k
  radiusHess : ∀ x i, X.frame.H (X.frame.R X.height) x i =
    X.r x i * (X.r x i - X.height x) + ∑ j, X.frame.G X.height x j * A x j i i
  detGrad : ∀ x i, X.frame.G X.det x i = X.det x * ∑ j, κ X.r x j * A x i j j
  detHess : ∀ x i, X.frame.H (fun z => Real.log (X.det z)) x i =
    (∑ j, κ X.r x j * (B x j i + X.r x j - X.r x i)) -
    ∑ j, ∑ k, κ X.r x j * κ X.r x k * (A x i j k)^2
  normTime : ∀ x, X.frame.dt (W X.r) x =
    -2 * ∑ i, (κ X.r x i)^3 * (X.frame.H (X.frame.dt X.height) x i + X.frame.dt X.height x)
  normGrad : ∀ x j, X.frame.G (W X.r) x j = -2 * ∑ i, (κ X.r x i)^3 * A x j i i
  normHess : ∀ x j, X.frame.H (W X.r) x j =
    ∑ i, (-2 * (κ X.r x i)^3 * B x j i +
      4 * (κ X.r x i)^3 * (∑ l, κ X.r x l * (A x j i l)^2) +
      2 * ∑ l, (κ X.r x i)^2 * (κ X.r x l)^2 * (A x j i l)^2)

variable {X : Path n}

theorem Identities.rate_smooth (J : X.Identities) (hs : X.SmoothTime)
    (hf : Paper.Smooth f) (P : Speed ϕ)
    (he : ∀ t ∈ X.D, ∀ u, HasDerivWithinAt (fun z => X.h z u) (X.v f ϕ t u) X.D t) :
    X.frame.smooth X.rate := by
  have hh := frame_height hs he
  have hp (x : X.Points) : 0 < X.height x := (X.M x.1.val).pos x.2
  have hv : X.frame.smooth (Regularity.V X.height X.det (fun x => f x.2) ϕ) :=
    X.frame.mul (X.frame.mul (X.frame.mul (X.frame_datum hf) hh)
      (X.frame.chain hh hp P.smooth).1) J.sσ
  have hr := X.frame.div (X.frame.sub hv J.sv) hh hp
  convert hr using 1
  funext x
  rw [frame_motion hs he,sub_sub_cancel,mul_div_cancel_right₀ _ (hp x).ne']

end Path

def PrincipalIdentities (n : ℕ) : Prop :=
  ∀ X : Path n, X.SmoothTime → Nonempty X.Identities

end Orlicz
