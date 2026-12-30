import Orlicz.ChristoffelEmbeddingField
import ChristoffelMinkowski.SmoothAreaBody

/-! # The embeddings in (5.1)

The labels are initially the unit normals of the sphere of radius a.
The equation for the labels cancels the tangential component of the
time derivative of the inverse Gauss map plus the position vector.
-/

noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open ParabolicCurvature ParabolicCurvature.Analysis ParabolicCurvature.Evolution

namespace Orlicz.Christoffel

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 850000

variable {n k : ℕ} {a b p t T : ℝ} {F : (Fin n → ℝ) → ℝ}
    {f : Ambient n → ℝ} {P : Point n → ℝ} {u : ℝ → Ambient n → ℝ}

open LabelFlow Continuation

namespace Motion

/-- Smooth embeddings satisfying (5.1) on the whole half-line.
The function u is their support in the normal direction, independently
of the choice of labels. -/
structure Parametrized (k : ℕ) (p : ℝ) (f : Ambient n → ℝ) (F : (Fin n → ℝ) → ℝ)
    (a : ℝ) (u : ℝ → Ambient n → ℝ) where
  x : ℝ → C(Directions n, Ambient n)
  ν : ℝ → Directions n → Directions n
  κ : ℝ → Directions n → Fin n → ℝ
  initial : ∀ y, x 0 y = a • y.val
  start : ∀ y, ν 0 y = y
  spacetime : ∃ Z : ℝ → Ambient n → Ambient n, ∀ t, 0 ≤ t → ∀ y : Directions n,
    Z t y.val = x t y ∧ ContDiffAt ℝ ∞ Z.uncurry (t,y.val)
  normals : ∃ N : ℝ → Ambient n → Ambient n, ∀ t, 0 ≤ t → ∀ y : Directions n,
    N t y.val = (ν t y).val ∧ ContDiffAt ℝ ∞ N.uncurry (t,y.val)
  embedded : ∀ t, 0 ≤ t → IsClosedEmbedding (x t)
  immersed : ∀ t, 0 ≤ t → Immersed (x t)
  outward : ∀ t, 0 ≤ t → Embedding.Outward (x t) (ν t)
  support : ∀ t, 0 ≤ t → ∀ y : Directions n, Embedding.support (x t) y = u t y.val
  boundary : ∀ t, 0 ≤ t → range (x t) =
    frontier (Approximation.body (fun v : Directions n => u t v.val))
  strict : ∀ t, 0 ≤ t → StrictConvex ℝ (Approximation.body (fun v : Directions n => u t v.val))
  origin : ∀ t, 0 ≤ t → (0 : Ambient n) ∈
    interior (Approximation.body (fun v : Directions n => u t v.val))
  radii : ∀ t, 0 ≤ t → ∀ y, PrincipalRadii (Embedding.support (x t)) (ν t y)
    (fun i => (κ t y i)⁻¹)
  motion : ∀ t, 0 ≤ t → ∀ y, HasDerivAt (fun r => x r y)
    (normalSpeed k p f F (x t y) (ν t y) (κ t y) • (ν t y).val - x t y) t

namespace Family

variable (E : Family P u) (R : Orlicz.Lift.Trajectories E.drift)

def position (t : ℝ) (x : Ambient n) := G E.s t (R.M t x)

theorem smooth_position (ht : 0 ≤ t) (y : Directions n) :
    ContDiffAt ℝ ∞ (E.position R).uncurry (t,y.val) := by
  have hg : ContDiffAt ℝ ∞ (G E.s).uncurry (t,R.M t y.val) := by
    rw [R.value]
    exact E.smooth_gauss ht _
  exact hg.comp (f:=fun p : ℝ × Ambient n => (p.1,R.M p.1 p.2)) (t,y.val)
    (contDiffAt_fst.prodMk (R.smooth t ht y))

theorem restriction (ht : 0 ≤ t) (y : Directions n) :
    restrictPosition (E.position R t) y = (E.B t).embedding (R.ν t y) := by
  rw [(near_position (E.smooth_position R ht)).self_of_nhds y,position,R.value,
    E.gauss_model ht]
  rfl

theorem velocity (H : Speed k p f F P) (ht : 0 ≤ t) (y : Directions n) :
    HasDerivAt (fun r => restrictPosition (E.position R r) y)
      (normalSpeed k p f F (restrictPosition (E.position R t) y) (R.ν t y)
        (fun i => ((E.B t).radii (R.ν t y) i)⁻¹) • (R.ν t y).val -
          restrictPosition (E.position R t) y) t := by
  let w := R.ν t y
  have he : G E.s t w.val = restrictPosition (E.position R t) y := by
    rw [E.restriction R ht,E.gauss_model ht]
    rfl
  have hd := E.along ht w (γ:=fun r => R.M r y.val) (R.value t y) (R.equation t ht y)
  rw [E.normal_eq ht w H,he] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [near_position (E.smooth_position R ht)] with r hr
  exact hr y

end Family

theorem parametrized (H : Speed k p f F P) (S : Global P (rootDomain n) u)
    (hu : u 0 = fun _ => a) : Nonempty (Parametrized k p f F a u) := by
  obtain ⟨E⟩ := family H S
  obtain ⟨R⟩ := Orlicz.Lift.trajectories E.drift_tangent (fun _ ht => E.drift_smooth ht)
  let Y := fun t => restrictPosition (E.position R t)
  have hh (t) (ht : 0 ≤ t) : IsClosedEmbedding (Y t) ∧ Immersed (Y t) ∧
      Embedding.Outward (Y t) (R.ν t) ∧
      (∀ y : Directions n, Embedding.support (Y t) y = (E.B t).s y.val) ∧
      range (Y t) = frontier (Introduction.supportBody (E.B t) : Set (Ambient n)) := by
    obtain ⟨g,hg⟩ := R.labels t ht
    have he (y) : Y t y = 0 + (E.B t).embedding (R.ν t y) :=
      (E.restriction R ht y).trans (zero_add _).symm
    obtain ⟨ho,hi⟩ := translated_geometry (E.strict t ht) hg.bijective he
    refine ⟨(Y t).continuous.isClosedEmbedding hi,hg.immersion (E.strict t ht) he,ho,?_,?_⟩
    · intro y
      rw [(translated_support (E.strict t ht) hg.bijective he).2 y,inner_zero_left,add_zero]
    · rw [← (Introduction.supportBody_frontier (E.B t) (E.strict t ht)).2]
      exact (show ⇑(Y t) = (E.B t).embedding ∘ R.ν t from funext (E.restriction R ht)) ▸
        hg.bijective.2.range_comp (E.B t).embedding
  have hb (t) (ht : 0 ≤ t) : Approximation.body (fun v : Directions n => u t v.val) =
      (Introduction.supportBody (E.B t) : Set (Ambient n)) := by
    rw [← E.agrees t ht,← E.support t ht]
    rfl
  exact ⟨{
    x := Y
    ν := R.ν
    κ := fun t y i => ((E.B t).radii (R.ν t y) i)⁻¹
    initial := fun y => by
      change restrictPosition (E.position R 0) y = _
      rw [(near_position (E.smooth_position R le_rfl)).self_of_nhds y,
        Family.position,R.value,R.start,G,E.agrees 0 le_rfl,hu]
      simp [LabelFlow.inverseGauss]
    start := R.start
    spacetime := ⟨E.position R,fun _ ht y =>
      ⟨((near_position (E.smooth_position R ht)).self_of_nhds y).symm,
        E.smooth_position R ht y⟩⟩
    normals := ⟨R.M,fun t ht y => ⟨R.value t y,R.smooth t ht y⟩⟩
    embedded := fun t ht => (hh t ht).1
    immersed := fun t ht => (hh t ht).2.1
    outward := fun t ht => (hh t ht).2.2.1
    support := fun t ht y => by
      rw [(hh t ht).2.2.2.1 y,E.support t ht,E.agrees t ht]
    boundary := fun t ht => by rw [hb t ht]; exact (hh t ht).2.2.2.2
    strict := fun t ht => by
      rw [hb t ht]
      exact (Introduction.supportBody_frontier _ (E.strict t ht)).1
    origin := fun t ht => by rw [hb t ht]; exact Introduction.supportBody_inside _
    radii := fun t ht y => by
      simp only [inv_inv]
      rw [funext (hh t ht).2.2.2.1]
      exact ⟨E.strict t ht _,(E.B t).principal _⟩
    motion := fun _ ht => E.velocity R H ht }⟩

end Motion

end Orlicz.Christoffel
