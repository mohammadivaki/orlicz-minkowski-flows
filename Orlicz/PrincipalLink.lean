import Orlicz.PrincipalIdentities
import Orlicz.PrincipalBounds
noncomputable section
open Set Filter Topology MeasureTheory ConvexBody
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
namespace Orlicz
variable {n : ℕ}
variable {ϕ Φ : ℝ → ℝ} {μ : Measure (Directions n)} {f : Profile n}

open Regularity
namespace Path
variable {X : Path n}

/-- Equip a smooth solution of the scalar equation with the principal frame
used for the estimates in Section 3. -/
def Identities.evolution (J : X.Identities) (hn : 0 < n)
    (hf : Paper.Smooth f) (hp : ∀ u, 0 < f u) (P : Speed ϕ)
    (hs : X.SmoothTime)
    (he : ∀ t ∈ X.D, ∀ u, HasDerivWithinAt (fun z => X.h z u) (X.v f ϕ t u) X.D t) : X.Evolution f ϕ where
  smooth := hs
  equation := he
  frame := {
    toFrame := X.frame
    hn := hn
    ph := fun x => (X.M x.1.val).pos x.2
    pr := fun x => ((X.M x.1.val).principal x.2).1
    pf := fun x => hp x.2
    pϕ := P.pos
    det := fun x => ((X.M x.1.val).density x.2).symm.trans (pk_top _)
    sh := frame_height hs he
    sη := J.rate_smooth hs hf P he
    sf := X.frame_datum hf
    sϕ := P.smooth
    sσ := J.sσ
    sR := J.sR
    sW := J.sW
    spatial := by
      intro x i
      change deriv (fun _ : ℝ => X.rate x) 0 = 0 ∧ deriv (deriv (fun _ : ℝ => X.rate x)) 0 = 0
      simp
    motion := frame_motion hs he
    radii := X.frame_radii
    static := by
      intro x
      change derivWithin (fun _ : ℝ => f x.2) (X.frame.side x) 0 = 0
      simp
    radiusTime := J.radiusTime
    radiusGrad := J.radiusGrad
    detTime := J.detTime
    A := J.A
    B := J.B
    codazzi := J.codazzi
    radiusHess := J.radiusHess
    detGrad := J.detGrad
    detHess := J.detHess
    normTime := J.normTime
    normGrad := J.normGrad
    normHess := J.normHess
    radialSupport := X.frame_radial
    bounded := X.frame_bounded hf hp }
  initial := X.frame_initial

end Path
end Orlicz
