import Orlicz.CounterTimeCylinder
import Orlicz.CounterTimeScale
import Orlicz.CounterVolReflectionBase
import Orlicz.CounterChartProjection
import Orlicz.CounterRegion

/-! # The time map on the shrinking tube -/

noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff NNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical ChristoffelMinkowski.Short
open TauCeti TauCeti.ParabolicSpaceTime
open ParabolicCurvature.Analysis

namespace Orlicz.Counter.Time

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000

attribute [local instance] derivativesGroup derivativesSpace bilinearGroup bilinearSpace
  dualGroup dualSpace derivativesFinite

variable {α : ℝ≥0} {T : ℝ} {n : ℕ}

open MeasureTheory ParabolicCurvature ParabolicCurvature.Evolution

abbrev State (α : ℝ≥0) := Coordinates (Space 2 α)

def admissible (ε : ℝ) (p : ℝ × ℝ) (b : Space 2 α) : Prop :=
  (∃ w, Represents b w) ∧ Symmetric (Chart.value α b) ∧ Chart.P α ε p b = b

def support (ε : ℝ) (s : State α) : Profile 2 :=
  Hp ε s.1.1 s.1.2 + Chart.value α (s.2.1 • Chart.lift α ε s.1 + s.2.2)

def Segment (α : ℝ≥0) (G : Point 2 → ℝ) (T : ℝ) (a b : Profile 2) (ε : ℝ) (p : ℝ × ℝ) (M : ℝ) : Prop :=
  ∃ (Y : Jets 2 α T) (u : ℝ → Ambient 2 → ℝ),
    (∀ x : Directions 2, u 0 x.val = a x) ∧
    (∀ x : Directions 2, u T x.val = b x) ∧
    (∀ t : Icc (0:ℝ) T, ∀ x : Directions 2, |u t x.val - Hp ε p.1 p.2 x| ≤ M) ∧
    (∀ p, Y p ∈ rootDomain 2) ∧
    (∀ t : Icc (0:ℝ) T, ∀ x : Directions 2, ContDiffAt ℝ 2 (u t) x.val) ∧
    ∀ x : Directions 2, ∀ t : Icc (0:ℝ) T,
      Y (slabMk x t) = data (u t) x.val ∧
      HasDerivWithinAt (fun r => u r x.val) (G (data (u t) x.val)) (Icc 0 T) t

structure TimeMap (ε a T D : ℝ) (m : ℕ) (F : ℝ → Pair)
    (G : Point 2 → ℝ) (step : State α → State α) (r : ℝ) : Prop where
  cont : ContinuousOn step (tube (admissible ε) a r m)
  stable : ∀ s ∈ tube (admissible ε) a r m, admissible ε (step s).1 (step s).2.2
  estimate : ∀ s ∈ tube (admissible ε) a r m,
    Estimates s.1 s.2.1 s.2.2 (U (Gram ε) (Counter.W ε F) s.1.1 s.1.2) T D
      (err m s.1.1) (err (m+2) s.1.1) (step s)
  segment : ∀ s ∈ tube (admissible ε) a r m,
    Segment α G T (support ε s) (support ε (step s)) ε s.1 (D * err (m+2) s.1.1)

def TimeMaps (α : ℝ≥0) : Prop :=
  ∃ T : ℝ, 1 < T ∧ 4 ≤ Real.exp (2*T) ∧
  ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ F : ℝ → Pair,
    Perturbation F → Vol.Decay F →
    ∃ (m : ℕ) (D : ℝ) (G : Point 2 → ℝ) (step : State α → State α),
      0 < D ∧ Scalar.Operator (f ε) (Counter.speed F) G ∧
      ∀ᶠ r in 𝓝[>] (0:ℝ), TimeMap ε a T D m F G step r

end Orlicz.Counter.Time
