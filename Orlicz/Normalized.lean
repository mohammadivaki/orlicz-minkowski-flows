import Orlicz.Forced
import Orlicz.NormalizedHigher
import Orlicz.PrincipalProof
import Orlicz.PrincipalLink
import Orlicz.NormalizedContinuation
import Orlicz.NormalizedUnique
import Orlicz.Symmetry
noncomputable section
open Set Filter Topology MeasureTheory ConvexBody
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
namespace Orlicz
variable {n : ℕ}
variable {ϕ Φ : ℝ → ℝ} {μ : Measure (Directions n)} {f : Profile n}


theorem Nonlocal.existence (hn : 0 < n) [IsFiniteMeasure μ]
    (M : Surface n) (d : Datum f μ) (P : Speed ϕ) :
    ∃ X : Path n, X.M 0 = M ∧ X.Normalized μ ϕ ∧ X.SmoothTime ∧
      (∀ t ∈ X.D, ∀ u, HasDerivWithinAt (fun z => X.h z u) (X.v f ϕ t u) X.D t) ∧ X.Continuation := by
  have B : Nonlocal.Unique μ f ϕ := Nonlocal.unique hn d P
  obtain ⟨X,H⟩ := Nonlocal.maximal (Nonlocal.short hn d P) B M
  exact ⟨X,H.start,H.normal,H.smooth,H.equation,H.continuation (Nonlocal.short hn d P) B (Nonlocal.higher hn d P)⟩

theorem Nonlocal.evolve (hn : 0 < n) [IsFiniteMeasure μ] {s : ℝ}
    {G : Symmetry n} (M : Surface n) (d : Datum f μ) (P : Speed ϕ) (Q : Primitive ϕ Φ s)
    (hG : Approx.Orthogonal G) (hf : Invariant G f) (hM : Invariant G M.h) :
    ∃ X : Path n, X.M 0 = M ∧ X.Normalized μ ϕ ∧ X.SmoothTime ∧
      Nonempty (X.Motion μ f ϕ Φ s) ∧ (∀ t ∈ X.D, Invariant G (X.h t)) ∧ X.Continuation := by
  obtain ⟨X,hX,N,hs,he,C⟩ := Nonlocal.existence hn M d P
  obtain ⟨J⟩ := principal_identities hn X hs
  have H := J.evolution hn d.smooth d.pos P hs he
  have hi := H.invariant d P N hG hf (by unfold Path.h; rwa [hX])
  exact ⟨X,hX,N,hs,⟨H.motion d P Q⟩,hi,C⟩

end Orlicz
