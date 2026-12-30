import Orlicz.EmbeddingGeometry

/-! # Lifting the scalar equation to (2.1) and (2.3)

The change of labels works for every smooth initial parametrization by the
sphere. The same family of embeddings is defined on the whole half-line.
Its restriction at each time is the boundary of the given convex body.
-/

noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace Orlicz

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 650000

variable {n : ℕ} {X : Path n} {f : Profile n} {ϕ : ℝ → ℝ} {a t : ℝ}

open LabelFlow Continuation Lift

namespace Path

variable (X : Path n)

theorem lift_labels (hd : X.D = Ici 0) (H : X.SmoothTime)
    (he : ∀ t ∈ X.D, ∀ u, HasDerivWithinAt (fun z => X.h z u) (X.v f ϕ t u) X.D t)
    (A : Orlicz.Speed ϕ) {α : Directions n → Directions n} {g : Ambient n → Ambient n}
    (h : Labels g α) :
    ∃ W : X.GeometricFlow f ϕ, W.ν 0 = α ∧
      ∀ y, W.x 0 y = (model (X.M 0)).embedding (α y) := by
  obtain ⟨E⟩ := Lift.extension hd H he A
  obtain ⟨R⟩ := Lift.trajectories E.drift_tangent (fun _ ht => E.drift_smooth ht)
  let Y := fun t => restrictPosition (E.position R g t)
  let ν := fun t => R.ν t ∘ α
  have hh (t) (ht : 0 ≤ t) : IsClosedEmbedding (Y t) ∧ Immersed (Y t) ∧
      Embedding.Outward (Y t) (ν t) ∧ Embedding.support (Y t) = X.h t ∧
      range (Y t) = frontier ((X.M t).K : Set (Ambient n)) := by
    obtain ⟨k,hk⟩ := R.labels t ht
    exact Lift.geometry (h.comp hk) (E.restriction R h ht)
  let W : X.GeometricFlow f ϕ := {
    x := Y
    ν := ν
    spacetime := ⟨E.position R g,fun _ ht y =>
      ⟨((near_position (E.smooth_position R h ht)).self_of_nhds y).symm,
        E.smooth_position R h ht y⟩⟩
    normals := ⟨fun t w => R.M t (g w),fun _ ht y =>
      ⟨by simp only [ν,Function.comp_apply,h.value,R.value],E.smooth_normal R h ht y⟩⟩
    embedded := fun t ht => (hh t ht).1
    immersed := fun t ht => (hh t ht).2.1
    outward := fun t ht => (hh t ht).2.2.1
    support := fun t ht => (hh t ht).2.2.2.1
    boundary := fun t ht => (hh t ht).2.2.2.2
    strict := fun t _ => strict_body (X.M t)
    radii := fun t ht y => by
      rw [(hh t ht).2.2.2.1]
      exact (X.M t).principal _
    motion := fun _ ht => E.velocity R h ht }
  refine ⟨W,funext fun y => R.start (α y),fun y => ?_⟩
  change restrictPosition (E.position R g 0) y = _
  rw [E.restriction R h le_rfl,R.start]

/-- Lift with the prescribed initial embedding and outer unit normal. -/
theorem geometric_flow_initial (hd : X.D = Ici 0) (H : X.SmoothTime)
    (he : ∀ t ∈ X.D, ∀ u, HasDerivWithinAt (fun z => X.h z u) (X.v f ϕ t u) X.D t)
    (A : Orlicz.Speed ϕ) {Z : C(Directions n,Ambient n)} {α : Directions n → Directions n}
    (ho : Embedding.Outward Z α) (hi : Function.Injective Z)
    (hs : Immersed Z) (hZ : Embedding.support Z = X.h 0) :
    ∃ W : X.GeometricFlow f ϕ, W.x 0 = Z ∧ W.ν 0 = α := by
  obtain ⟨W,hν,hx⟩ := X.lift_labels hd H he A (Lift.initial_labels ho hi hs hZ)
  exact ⟨W,ContinuousMap.ext fun y => (hx y).trans (Lift.point_eq ho hZ y).symm,hν⟩

/-- The lift beginning in Gauss coordinates. Once the smooth scalar
solution is known, the lift needs only smoothness and positivity of ϕ. -/
theorem geometric_flow (hd : X.D = Ici 0) (H : X.SmoothTime)
    (he : ∀ t ∈ X.D, ∀ u, HasDerivWithinAt (fun z => X.h z u) (X.v f ϕ t u) X.D t)
    (_hf : Paper.Smooth f) (_hp : ∀ x, 0 < f x) (A : Orlicz.Speed ϕ) (_hn : 0 < n) :
    Nonempty (X.GeometricFlow f ϕ) := by
  have h : Labels (id : Ambient n → Ambient n) id := by
    refine ⟨fun _ => rfl,Function.bijective_id,fun _ => contDiffAt_id,fun y => ?_⟩
    rw [fderiv_id]
    exact Function.injective_id.injOn
  obtain ⟨W,_⟩ := X.lift_labels hd H he A h
  exact ⟨W⟩

variable {X}
namespace GeometricFlow

/-- Equation (2.1). -/
theorem normalized_velocity (W : X.GeometricFlow f ϕ) {μ : MeasureTheory.Measure (Directions n)}
    (hd : X.D = Ici 0) (N : X.Normalized μ ϕ) (ht : 0 ≤ t) (y : Directions n) :
    HasDerivAt (fun r => W.x r y)
      ((f (W.ν t y) * ⟪W.x t y,(W.ν t y).val⟫ * ϕ ⟪W.x t y,(W.ν t y).val⟫ /
          (X.M t).gaussCurvature (W.ν t y)) • (W.ν t y).val -
        zeta μ ϕ (X.M t) • W.x t y) t := by
  rw [← N t (by rwa [hd])]
  exact W.motion t ht y

/-- Equation (2.3). -/
theorem local_velocity (W : X.GeometricFlow f ϕ)
    (hd : X.D = Ici 0) (N : X.Local) (ht : 0 ≤ t) (y : Directions n) :
    HasDerivAt (fun r => W.x r y)
      ((f (W.ν t y) * ⟪W.x t y,(W.ν t y).val⟫ * ϕ ⟪W.x t y,(W.ν t y).val⟫ /
          (X.M t).gaussCurvature (W.ν t y)) • (W.ν t y).val - W.x t y) t := by
  have hv := W.motion t ht y
  rwa [vectorSpeed,N t (by rwa [hd]),one_smul] at hv

end GeometricFlow
end Path

end Orlicz
