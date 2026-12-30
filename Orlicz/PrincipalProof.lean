import Orlicz.PrincipalIdentities
import Orlicz.PrincipalSpatial
import Orlicz.PrincipalRadius
import Orlicz.PrincipalSmooth
import Orlicz.PrincipalJacobi
noncomputable section
open Set Filter Topology MeasureTheory ConvexBody
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
namespace Orlicz
variable {n : ℕ}

open Orlicz.Path

/-- All principal-frame identities used in the curvature estimates hold
for a smooth family of strictly convex supports. -/
theorem principal_identities (hn : 0 < n) : PrincipalIdentities n := by
  intro X H
  exact ⟨⟨H.sσ hn,frame_sR H,H.sW hn,H.sv,frame_radiusTime H,frame_radiusGrad H,
    H.detTime,X.A,X.B,X.A_codazzi,frame_radiusHess H,X.detGrad,X.detHess,H.normTime,
    X.normGrad,X.normHess⟩⟩

end Orlicz
