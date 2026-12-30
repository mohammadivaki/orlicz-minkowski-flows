import Orlicz.LocalSlabs
import Orlicz.LocalSupport
import Orlicz.Motion
noncomputable section
open Set Filter Topology MeasureTheory ConvexBody
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
namespace Orlicz
variable {n : ℕ}
open ParabolicCurvature ParabolicCurvature.Analysis ParabolicCurvature.Evolution
namespace Scalar
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 650000

variable {f : Profile n} {ϕ : ℝ → ℝ} {P : Point n → ℝ}

variable {M : Surface n} {X : Path n}

/-- Compatibility with every local solution of the scalar equation. -/
structure Maximal (P : Point n → ℝ) (M : Surface n) (X : Path n) : Prop where
  start : X.M 0 = M
  interval : X.D = domain P M
  local_eq : X.Local
  agreement : ∀ {T u}, Slab P M T u → ∀ t ∈ Ico 0 T, ∀ x : Directions n, X.h t x = u t x.val

theorem maximal (E : Operator f ϕ P) (M : Surface n) : ∃ X, Maximal P M X := by
  obtain ⟨hs,hi⟩ := initial M
  obtain ⟨T,hT,u,hu,H⟩ := Analysis.start (rootDomain_open n) E.smooth hs hi
    (fun x => E.elliptic _ (hi x))
  have hz : (0:ℝ) ∈ domain P M := ⟨T,u,⟨hT,hu,H⟩,le_rfl,hT⟩
  have hp (z : ℝ) : ∃ N : Surface n, (z = 0 → N = M) ∧ ∀ {R v}, Slab P M R v →
      z ∈ Ico 0 R → ∀ x : Directions n, N.h x = v z x.val := by
    by_cases hz₀ : z = 0
    · subst z
      refine ⟨M,fun _ => rfl,fun h _ x => ?_⟩
      rw [h.init,Analysis.normalize,Continuation.direction_unit]
      rfl
    by_cases hz : z ∈ domain P M
    · obtain ⟨R,w,K,ht⟩ := hz
      have h := Ico_subset_Icc_self ht
      obtain ⟨N,hN⟩ := model (K.flow.smooth h) (fun x => (K.flow.eqn z h x).1)
      refine ⟨N,fun h => (hz₀ h).elim,fun J hs x => ?_⟩
      rw [(hN x).1,K.consistent E J ht hs]
    exact ⟨M,fun _ => rfl,fun {R v} J ht => (hz ⟨R,v,J,ht⟩).elim⟩
  choose Y hY using hp
  have hd : domain P M ⊆ Ici 0 := by
    rintro z ⟨_,_,_,hz⟩
    exact hz.1
  let X : Path n := ⟨domain P M,hz,hd,domain_convex P M,Y,fun _ => 1⟩
  exact ⟨X,(hY 0).1 rfl,rfl,fun _ _ => rfl,fun h z ht => (hY z).2 h ht⟩

theorem Maximal.equation (H : Maximal P M X) (E : Operator f ϕ P) :
    ∀ t ∈ X.D, ∀ x, HasDerivWithinAt (fun z => X.h z x) (X.v f ϕ t x) X.D t := by
  intro t ht x
  unfold Path.v
  rw [H.local_eq t ht,H.interval]
  rw [H.interval] at ht
  obtain ⟨_,_,S,hs⟩ := ht
  exact S.deriv E (Y := X.M) (H.agreement S) hs x

theorem Maximal.slabs (H : Maximal P M X) :
    ∀ t ∈ X.D, ∃ T : ℝ, 0 < T ∧ t < T ∧ Ico 0 T ⊆ X.D ∧
      ∃ u, Analysis.Flow P (rootDomain n) (Icc 0 T) u ∧
        ∀ z ∈ Ico 0 T, ∀ x : Directions n, X.h z x = u z x.val := by
  rw [H.interval]
  rintro t ⟨T,u,S,h⟩
  exact ⟨T,S.positive,h.2,fun _ hz => ⟨T,u,S,hz⟩,u,S.flow,H.agreement S⟩

/-- Smooth local solvability of the support equation (2.3) on the maximal
interval, with an arbitrary smooth strictly convex initial hypersurface. -/
theorem local_existence (hn : 0 < n) (hf : Paper.Smooth f) (hp : ∀ u, 0 < f u)
    (A : Speed ϕ) (M : Surface n) :
    ∃ (P : Point n → ℝ) (X : Path n), Operator f ϕ P ∧ Maximal P M X ∧
      (∃ T : ℝ, 0 < T ∧ Ico 0 T ⊆ X.D) ∧
      ∀ t ∈ X.D, ∀ x, HasDerivWithinAt (fun z => X.h z x) (X.v f ϕ t x) X.D t := by
  obtain ⟨P,E⟩ := operator_exists hn hf hp A
  obtain ⟨X,H⟩ := maximal E M
  obtain ⟨T,hT,_,ht,_⟩ := H.slabs _ X.start
  exact ⟨P,X,E,H,⟨T,hT,ht⟩,H.equation E⟩

end Scalar
end Orlicz
