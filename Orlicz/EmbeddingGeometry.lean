import Orlicz.EmbeddingInitial
import Orlicz.EmbeddingField

/-! # The embedded hypersurfaces in (2.1) and (2.3)

The Gauss curvature is the product of the reciprocals of the principal
radii. The equation for the embedding includes the full dilation term.
-/

noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace Orlicz

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 650000

variable {n : ℕ} {X : Path n} {f : Profile n} {ϕ : ℝ → ℝ} {a t : ℝ}

open LabelFlow Continuation

def Surface.gaussCurvature (M : Surface n) (u : Directions n) : ℝ :=
  ∏ i, (M.radii u i)⁻¹

theorem Surface.curvature_eq (M : Surface n) (u : Directions n) :
    M.gaussCurvature u = (M.σ u)⁻¹ := by
  rw [Surface.gaussCurvature,Finset.prod_inv_distrib,← pk_top,M.density]

/-- The velocity of the embedding in (2.1) for η = ζ and in (2.3)
for η = 1. The argument u is the outer unit normal at p. -/
def Path.vectorSpeed (X : Path n) (f : Profile n) (ϕ : ℝ → ℝ)
    (t : ℝ) (p : Ambient n) (u : Directions n) : Ambient n :=
  (f u * ⟪p,u.val⟫ * ϕ ⟪p,u.val⟫ / (X.M t).gaussCurvature u) • u.val - X.η t • p

/-- A smooth family of embeddings with the prescribed position derivative.
The extension at time zero is required only for smoothness. -/
structure Path.GeometricFlow (X : Path n) (f : Profile n) (ϕ : ℝ → ℝ) where
  x : ℝ → C(Directions n, Ambient n)
  ν : ℝ → Directions n → Directions n
  spacetime : ∃ Z : ℝ → Ambient n → Ambient n, ∀ t, 0 ≤ t → ∀ y : Directions n,
    Z t y.val = x t y ∧ ContDiffAt ℝ ∞ Z.uncurry (t,y.val)
  normals : ∃ N : ℝ → Ambient n → Ambient n, ∀ t, 0 ≤ t → ∀ y : Directions n,
    N t y.val = (ν t y).val ∧ ContDiffAt ℝ ∞ N.uncurry (t,y.val)
  embedded : ∀ t, 0 ≤ t → IsClosedEmbedding (x t)
  immersed : ∀ t, 0 ≤ t → Immersed (x t)
  outward : ∀ t, 0 ≤ t → Embedding.Outward (x t) (ν t)
  support : ∀ t, 0 ≤ t → Embedding.support (x t) = X.h t
  boundary : ∀ t, 0 ≤ t → range (x t) = frontier ((X.M t).K : Set (Ambient n))
  strict : ∀ t, 0 ≤ t → StrictConvex ℝ ((X.M t).K : Set (Ambient n))
  radii : ∀ t, 0 ≤ t → ∀ y, PrincipalRadii (Embedding.support (x t)) (ν t y)
    ((X.M t).radii (ν t y))
  motion : ∀ t, 0 ≤ t → ∀ y, HasDerivAt (fun r => x r y)
    (X.vectorSpeed f ϕ t (x t y) (ν t y)) t

namespace Lift

variable {α : Directions n → Directions n} {g : Ambient n → Ambient n}
    {M : Surface n} {Z : C(Directions n,Ambient n)}

/-- The reparametrization preserves the boundary and the support function. -/
theorem geometry (h : Labels g α) (he : ∀ y, Z y = (model M).embedding (α y)) :
    IsClosedEmbedding Z ∧ Immersed Z ∧ Embedding.Outward Z α ∧
      Embedding.support Z = M.h ∧ range Z = frontier (M.K : Set (Ambient n)) := by
  have he' (y) : Z y = 0 + (model M).embedding (α y) := (he y).trans (zero_add _).symm
  obtain ⟨ho,hi⟩ := translated_geometry (strict M) h.bijective he'
  refine ⟨Z.continuous.isClosedEmbedding hi,h.immersion (strict M) he',ho,?_,?_⟩
  · apply ContinuousMap.ext
    intro u
    rw [(translated_support (strict M) h.bijective he').2 u,inner_zero_left,add_zero]
    rfl
  · have hh := (Introduction.supportBody_frontier (model M) (strict M)).2
    rw [body_eq] at hh
    rw [← hh]
    exact (show ⇑Z = (model M).embedding ∘ α from funext he) ▸
      h.bijective.2.range_comp (model M).embedding

theorem strict_body (M : Surface n) : StrictConvex ℝ (M.K : Set (Ambient n)) := by
  have hh := (Introduction.supportBody_frontier (model M) (strict M)).1
  rwa [body_eq] at hh

namespace Extension

variable (E : Extension X f ϕ) (R : Trajectories E.drift)

def position (g : Ambient n → Ambient n) (t : ℝ) (x : Ambient n) :=
  G E.s t (R.M t (g x))

theorem smooth_normal (h : Labels g α) (ht : 0 ≤ t) (y : Directions n) :
    ContDiffAt ℝ ∞ (fun p : ℝ × Ambient n => R.M p.1 (g p.2)) (t,y.val) := by
  have hn : ContDiffAt ℝ ∞ R.M.uncurry (t,g y.val) := by
    rw [h.value]
    exact R.smooth t ht _
  exact hn.comp (f:=fun p : ℝ × Ambient n => (p.1,g p.2)) (t,y.val)
    (contDiffAt_fst.prodMk ((h.smooth y).comp (f:=Prod.snd) (t,y.val) contDiffAt_snd))

theorem smooth_position (h : Labels g α) (ht : 0 ≤ t) (y : Directions n) :
    ContDiffAt ℝ ∞ (E.position R g).uncurry (t,y.val) := by
  have hg : ContDiffAt ℝ ∞ (G E.s).uncurry (t,R.M t (g y.val)) := by
    rw [h.value,R.value]
    exact E.smooth_gauss ht _
  exact hg.comp (f:=fun p : ℝ × Ambient n => (p.1,R.M p.1 (g p.2))) (t,y.val)
    (contDiffAt_fst.prodMk (E.smooth_normal R h ht y))

theorem restriction (h : Labels g α) (ht : 0 ≤ t) (y : Directions n) :
    restrictPosition (E.position R g t) y = (model (X.M t)).embedding (R.ν t (α y)) := by
  rw [(near_position (E.smooth_position R h ht)).self_of_nhds y,position,h.value,R.value,
    E.gauss_model ht]
  rfl

theorem velocity (h : Labels g α) (ht : 0 ≤ t) (y : Directions n) :
    HasDerivAt (fun r => restrictPosition (E.position R g r) y)
      (X.vectorSpeed f ϕ t (restrictPosition (E.position R g t) y) (R.ν t (α y))) t := by
  let u := R.ν t (α y)
  have he : G E.s t u.val = restrictPosition (E.position R g t) y := by
    rw [E.restriction R h ht,E.gauss_model ht]
    rfl
  have hd := E.along ht u (γ:=fun r => R.M r (α y).val)
    (R.value t (α y)) (R.equation t ht (α y))
  have hi : ⟪G E.s t u.val,u.val⟫ = X.h t u := by
    rw [gauss_inner,E.support t ht]
    rfl
  change HasDerivAt _ (X.vectorSpeed f ϕ t _ u) t
  rw [← he,Path.vectorSpeed,hi,Surface.curvature_eq,div_inv_eq_mul]
  apply hd.congr_of_eventuallyEq
  filter_upwards [near_position (E.smooth_position R h ht)] with r hr
  rw [hr y,position,h.value]

end Extension
end Lift

end Orlicz
