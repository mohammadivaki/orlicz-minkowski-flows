import Orlicz.PrincipalProof
import Orlicz.PrincipalLink
import Orlicz.LocalBounds
import Orlicz.LocalCompact
noncomputable section
open Set Filter Topology MeasureTheory ConvexBody
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
namespace Orlicz
variable {n : ℕ}
variable {ϕ Φ : ℝ → ℝ} {μ : Measure (Directions n)} {f : Profile n}


/-- For the local equation we construct the maximal solution, pass to the
polar equation to obtain parabolic estimates, and return to the original
hypersurfaces to obtain compactness. -/
theorem local_flow (hn : 0 < n) (M : Surface n)
    (hf : Paper.Smooth f) (hp : ∀ u, 0 < f u) (P : Speed ϕ) :
    ∃ X : Path n, X.M 0 = M ∧ X.Local ∧ Nonempty (X.Evolution f ϕ) ∧ X.Continuation := by
  obtain ⟨Q,X,E,H,_,he⟩ := Scalar.local_existence hn hf hp P M
  have hs := H.smooth E
  obtain ⟨J⟩ := principal_identities hn X hs
  refine ⟨X,H.start,H.local_eq,⟨J.evolution hn hf hp P hs he⟩,?_⟩
  intro B R
  obtain ⟨hd,v,h₀,G,G',⟨K⟩⟩ := H.long_time hn hf hp P E B R
  exact ⟨hd,Scalar.precompact H v h₀ G G' K R B⟩

end Orlicz
