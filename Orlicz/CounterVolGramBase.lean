import Orlicz.CounterVolBase
import Orlicz.CounterCapsBase

/-! # The translation vectors and the Gram matrix -/

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Orlicz.Counter

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 650000

open scoped RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

variable {ε x y : ℝ} {p : ℝ × ℝ}

def basis (p : ℝ × ℝ) (i : Fin 2) : Ambient 2 :=
  ![e p.2,(R+p.1) • (!₂[-Real.sin p.2,Real.cos p.2,0] : Ambient 2)] i

def weight (ε : ℝ) (p : ℝ × ℝ) (u : Directions 2) :=
  g ε u / Hp ε p.1 p.2 u

def Gram (ε : ℝ) (p : ℝ × ℝ) : Mat :=
  Matrix.of fun i j => ∫ u, weight ε p u * ⟪basis p i,u.val⟫ * ⟪basis p j,u.val⟫ ∂area 2

namespace Vol

structure MetricData (B : ℝ × ℝ → Mat) (p : ℝ × ℝ) : Prop where
  smooth : ∀ i j, ContDiffAt ℝ ∞ (fun q => B q i j) p
  symm : B p 1 0 = B p 0 1
  det : 0 < (B p).det
  pos : 0 < B p 1 1

end Vol

end Orlicz.Counter
