import Orlicz.Embedding
import Orlicz.Local
import Orlicz.EvenPowers

/-! # The initial value problems in Section 2

We use the measure from Definition 4.1(4). The geometric solutions
preserve the prescribed initial embedding. Convergence of hypersurfaces
means smooth convergence in support coordinates.
-/

noncomputable section
open Set Filter Topology MeasureTheory ConvexBody
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
namespace Orlicz
variable {n : ℕ}
variable {ϕ Φ : ℝ → ℝ} {μ : Measure (Directions n)} {f : Profile n}


open Continuation

def dataMeasure (f : Profile n) : Measure (Directions n) :=
  (area n).withDensity (fun u => ENNReal.ofReal (1 / f u))

theorem data_finite (hf : ∀ u, 0 < f u) : IsFiniteMeasure (dataMeasure f) :=
  isFiniteMeasure_withDensity_ofReal
    (cint (continuous_const.div f.continuous (fun x => (hf x).ne'))).hasFiniteIntegral

variable {Z : C(Directions n,Ambient n)} {α : Directions n → Directions n}

/-- The initial hypersurface is parametrized by Z, with unit normal α. -/
structure InitialEmbedding (M : Surface n) (Z : C(Directions n,Ambient n))
    (α : Directions n → Directions n) : Prop where
  outward : Embedding.Outward Z α
  injective : Function.Injective Z
  immersed : Immersed Z
  support : Embedding.support Z = M.h

def Path.StartsAt (X : Path n) (f : Profile n) (ϕ : ℝ → ℝ)
    (Z : C(Directions n,Ambient n)) (α : Directions n → Directions n) :=
  ∃ W : X.GeometricFlow f ϕ, W.x 0 = Z ∧ W.ν 0 = α

theorem InitialEmbedding.lift {M : Surface n} {X : Path n} (I : InitialEmbedding M Z α)
    (h₀ : X.M 0 = M) (hd : X.D = Ici 0) (H : X.SmoothTime)
    (he : ∀ t ∈ X.D, ∀ u, HasDerivWithinAt (fun z => X.h z u) (X.v f ϕ t u) X.D t)
    (P : Speed ϕ) : X.StartsAt f ϕ Z α := by
  apply X.geometric_flow_initial hd H he P I.outward I.injective I.immersed
  rw [Path.h,h₀,I.support]

/-- Theorem 2.1 with the vector velocity (2.1) and the given initial map. -/
theorem theorem_2_1_geometric (hn : 0 < n) (hf : Paper.Smooth f) (hp : ∀ u, 0 < f u)
    (P : Speed ϕ) (M : Surface n) (I : InitialEmbedding M Z α)
    (he : ∀ u, f (opposite u) = f u) (hs : OriginSymmetric M.K)
    (A : EvenHypotheses (dataMeasure f) ϕ M) :
    ∃ X : Path n, X.M 0 = M ∧ X.Normalized (dataMeasure f) ϕ ∧ X.D = Ici 0 ∧
      X.StartsAt f ϕ Z α ∧ (∀ t ∈ X.D, OriginSymmetric (X.M t).K) ∧
      ∃ L γ, X.Cluster f ϕ L γ ∧ OriginSymmetric L.K := by
  let _ := data_finite hp
  have d : Datum f (dataMeasure f) := ⟨hf,hp,rfl⟩
  obtain ⟨X,h₀,N,hd,H,hv,hX,hL⟩ := theorem_2_1 hn d P M he hs A
  exact ⟨X,h₀,N,hd,I.lift h₀ hd H hv P,hX,hL⟩

/-- Long-time existence and smooth subconvergence for every initial
embedding under the hypotheses of Theorem 2.3. -/
theorem theorem_2_3_geometric_subsequence (hn : 0 < n) (hf : Paper.Smooth f)
    (hp : ∀ u, 0 < f u) (P : Speed ϕ) (S : SeparatedLimits f ϕ)
    (M : Surface n) (I : InitialEmbedding M Z α) :
    ∃ X : Path n, X.M 0 = M ∧ X.Local ∧ X.D = Ici 0 ∧ X.StartsAt f ϕ Z α ∧
      ∃ L, X.Cluster f ϕ L 1 := by
  let _ := data_finite hp
  have d : Datum f (dataMeasure f) := ⟨hf,hp,rfl⟩
  obtain ⟨X,h₀,N,hd,⟨H⟩,_,hL⟩ := theorem_2_3_subsequence hn d P S M
  exact ⟨X,h₀,N,hd,I.lift h₀ hd H.smooth H.equation P,hL⟩

/-- The full length argument of §3.2, with its gradient hypothesis explicit. -/
theorem theorem_2_3_geometric_of_gradient (hn : 0 < n) (hf : Paper.Smooth f)
    (hp : ∀ u, 0 < f u) (P : Speed ϕ) (S : SeparatedLimits f ϕ)
    (M : Surface n) (I : InitialEmbedding M Z α)
    (J : Path.GradientInequality (dataMeasure f) f ϕ (fromOne ϕ)) :
    ∃ X : Path n, X.M 0 = M ∧ X.Local ∧ X.D = Ici 0 ∧ X.StartsAt f ϕ Z α ∧
      ∃ L, Stationary f ϕ L 1 ∧ SmoothLimit atTop X.M L := by
  let _ := data_finite hp
  have d : Datum f (dataMeasure f) := ⟨hf,hp,rfl⟩
  obtain ⟨X,h₀,N,hd,H,hv,hL⟩ := theorem_2_3 hn d P S M J
  exact ⟨X,h₀,N,hd,I.lift h₀ hd H hv P,hL⟩

/-- Remark 2.4(1). The subsequential limit solves the regular Lᵖ-Minkowski problem. -/
theorem remark_2_4_subsequence (hn : 0 < n) (hf : Paper.Smooth f) (hp : ∀ u, 0 < f u)
    {p : ℝ} (h : (n:ℝ)+1 < p) (M : Surface n) (I : InitialEmbedding M Z α) :
    ∃ X : Path n, X.M 0 = M ∧ X.Local ∧ X.D = Ici 0 ∧ X.StartsAt f (powerSpeed p) Z α ∧
      ∃ L, X.Cluster f (powerSpeed p) L 1 :=
  theorem_2_3_geometric_subsequence hn hf hp (speed_power p) (remark_2_4 hp h) M I

end Orlicz
