import Orlicz.Area
import Orlicz.Regularity
noncomputable section
open Set Filter Topology MeasureTheory ConvexBody
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
namespace Orlicz
variable {n : ℕ}
variable {ϕ Φ : ℝ → ℝ} {μ : Measure (Directions n)} {f : Profile n}


structure Path (n : ℕ) where
  D : Set ℝ
  start : 0 ∈ D
  times : D ⊆ Ici 0
  interval : Convex ℝ D
  M : ℝ → Surface n
  η : ℝ → ℝ

namespace Path
variable (X : Path n)
abbrev h (t) := (X.M t).h
abbrev V (t) := vol (X.M t).K
abbrev E (μ : Measure (Directions n)) (Φ : ℝ → ℝ) (t) := entropy μ Φ (X.M t)
abbrev v (f : Profile n) (ϕ : ℝ → ℝ) (t) := velocity f ϕ (X.M t) (X.η t)
abbrev J (μ : Measure (Directions n)) (f : Profile n) (ϕ : ℝ → ℝ) (t) :=
  dissipation μ ϕ (X.M t) (X.v f ϕ t)
def Normalized (μ : Measure (Directions n)) (ϕ : ℝ → ℝ) :=
  ∀ t ∈ X.D, X.η t = zeta μ ϕ (X.M t)
def Local := ∀ t ∈ X.D, X.η t = 1

abbrev Points := X.D × Directions n
abbrev height (x : X.Points) := X.h x.1.val x.2
abbrev det (x : X.Points) := (X.M x.1.val).σ x.2
abbrev r (x : X.Points) := (X.M x.1.val).radii x.2
abbrev rate (x : X.Points) := X.η x.1.val
def Controlled := ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
  ∀ x : X.Points, X.height x ∈ Icc a b ∧ X.rate x ∈ Icc a b
def Regular := ∃ c d : ℝ, 0 < c ∧ 0 < d ∧
  ∀ x : X.Points, X.det x ∈ Icc c d ∧ ∀ i, X.r x i ∈ Icc c d
def Converges {ι : Type} (l : Filter ι) (t : ι → ℝ) (L : Surface n) :=
  SmoothLimit l (X.M ∘ t) L ∧ Tendsto (fun i => (X.M (t i)).K) l (𝓝 L.K) ∧
    Tendsto (fun i => (X.M (t i)).σ) l (𝓝 L.σ)
def Precompact := ∀ t : ℕ → ℝ, Tendsto t atTop atTop → ∃ L, ∃ j : ℕ → ℕ, StrictMono j ∧
  X.Converges atTop (t ∘ j) L

/-- The support equation and the two first variations on the maximal interval. -/
structure Motion (μ : Measure (Directions n)) (f : Profile n) (ϕ Φ : ℝ → ℝ) (s : ℝ) where
  equation : ∀ t ∈ X.D, ∀ u, HasDerivWithinAt (fun z => X.h z u) (X.v f ϕ t u) X.D t
  volume : ∀ t ∈ X.D, HasDerivWithinAt X.V (variation μ f (X.M t) (X.v f ϕ t)) X.D t
  entropy : ∀ t ∈ X.D, HasDerivWithinAt (X.E μ Φ) (s * flux μ ϕ (X.M t) (X.v f ϕ t)) X.D t
  frame : Regularity.Flow n X.height X.det X.rate X.r (fun x => f x.2) ϕ
  initial : ∀ x ∈ frame.init, x.1.val = 0

def Continuation := X.Controlled → X.Regular → X.D = Ici 0 ∧ X.Precompact

variable {X} {s : ℝ}

theorem Motion.continue_flow (H : X.Motion μ f ϕ Φ s) (C : X.Continuation)
    (B : X.Controlled) : X.D = Ici 0 ∧ X.Precompact := by
  apply C B
  obtain ⟨a,b,ha,hb,h⟩ := B
  exact Regularity.lemma_3_6 H.frame ha hb h

theorem monotone {D : Set ℝ} (hd : Convex ℝ D) {g g' : ℝ → ℝ}
    (h : ∀ t ∈ D, HasDerivWithinAt g (g' t) D t) (hp : ∀ t ∈ D, 0 ≤ g' t) :
    MonotoneOn g D := by
  have hh (t) (ht : t ∈ interior D) := (h t (interior_subset ht)).hasDerivAt
    (mem_interior_iff_mem_nhds.mp ht)
  apply monotoneOn_of_deriv_nonneg hd (fun t ht => (h t ht).continuousWithinAt)
    (fun t ht => (hh t ht).differentiableAt.differentiableWithinAt)
  intro t ht
  rw [(hh t ht).deriv]
  exact hp _ (interior_subset ht)

variable [IsFiniteMeasure μ]

theorem lemma_3_2 (H : X.Motion μ f ϕ Φ s) (d : Datum f μ) (P : Speed ϕ)
    (N : X.Normalized μ ϕ) :
    (∀ t ∈ X.D, HasDerivWithinAt X.V (X.J μ f ϕ t) X.D t) ∧
    ∀ t ∈ X.D, X.E μ Φ t = X.E μ Φ 0 ∧ X.V 0 ≤ X.V t := by
  let _ := d.openPos
  have hv (t) (ht : t ∈ X.D) : HasDerivWithinAt X.V (X.J μ f ϕ t) X.D t := by
    have hh := H.volume t ht
    unfold J v
    unfold v at hh
    rw [N t ht,eq_3_4 P _ (d.volume _)] at hh
    rwa [N t ht]
  have he (t) (ht : t ∈ X.D) : HasDerivWithinAt (X.E μ Φ) 0 X.D t := by
    have hh := H.entropy t ht
    unfold v at hh
    rwa [N t ht,eq_3_3 P _ (d.volume _),mul_zero] at hh
  have hu := monotone (g' := fun _ => 0) X.interval he (fun _ _ => le_rfl)
  have hl := monotone (g' := fun _ => -0) X.interval (g := fun z => -X.E μ Φ z)
    (fun t ht => (he t ht).neg) (fun _ _ => by simp)
  have hm := monotone X.interval hv (fun t _ => dissipation_nonneg P _ _)
  exact ⟨hv,fun t ht => ⟨le_antisymm (neg_le_neg_iff.mp (hl X.start ht (X.times ht)))
    (hu X.start ht (X.times ht)), hm X.start ht (X.times ht)⟩⟩

theorem lemma_3_2_local (H : X.Motion μ f ϕ Φ 1) (P : Speed ϕ)
    (N : X.Local) : ∀ t ∈ X.D, HasDerivWithinAt (fun t => X.V t - X.E μ Φ t)
      (X.J μ f ϕ t) X.D t := by
  intro t ht
  have hh := (H.volume t ht).sub (H.entropy t ht)
  unfold v at hh
  unfold J v
  rw [N t ht,one_mul,eq_3_5 P _] at hh
  rw [N t ht]
  exact hh

end Path
end Orlicz
