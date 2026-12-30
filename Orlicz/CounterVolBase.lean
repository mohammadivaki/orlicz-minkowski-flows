import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # The translation variables and their leading velocity -/

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Orlicz.Counter

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 650000

abbrev Pair := Fin 2 → ℝ
abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ

def U (B : ℝ × ℝ → Mat) (W : ℝ → ℝ → ℝ) (x y : ℝ) : Pair :=
  -((B (x,y))⁻¹.mulVec ![deriv (fun z => W z y) x, deriv (W x) y])

end Orlicz.Counter
