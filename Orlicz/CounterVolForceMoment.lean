import Orlicz.CounterChartProjection
import Orlicz.CounterTimeCylinder
import Orlicz.CounterUnit

/-! # The translation moments of the linear response -/

noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff NNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical ChristoffelMinkowski.Short
open TauCeti TauCeti.ParabolicSpaceTime
open ParabolicCurvature ParabolicCurvature.Analysis ParabolicCurvature.Evolution

namespace Orlicz.Counter

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000

attribute [local instance] derivativesGroup derivativesSpace bilinearGroup bilinearSpace
  dualGroup dualSpace derivativesFinite

namespace Time

variable {α : ℝ≥0} {T ε : ℝ} {p : ℝ × ℝ} {b : Space 2 α} {w : Ambient 2 → ℝ}

variable {F : ℝ → Pair} {s d x y : ℝ}

namespace Force


def proj (ε : ℝ) (p : ℝ × ℝ) (h : Directions 2 → ℝ) (i : Fin 2) :=
  ∫ u, weight ε p u * ⟪basis p i,u.val⟫ * h u ∂area 2

theorem response (hε : Small ε) (hα : 0 < α) (hα₁ : α < 1) (hT : 0 < T)
    (A : Plan α T) (hp : Chart.Good ε p) (hx : p.1 ∈ Icc 0 R)
    {h : Directions 2 → ℝ} (hc : Continuous h) (b : Round 2 α T)
    (hb : ∀ z, b z = h z.val.space)
    (hW : LinearSolves (rate (A.G ε) (base ε p)) (A.W (ε,p))) (i : Fin 2) :
    Chart.moment α ε p i (trace (Spectrum.t₁ hT) (A.W (ε,p) b)) = T * proj ε p h i := by
  obtain ⟨u,h₀,hu,he⟩ := hW.solve b
  have ht (t : Icc (0:ℝ) T) : Represents (trace t (A.W (ε,p) b)) (u t) :=
    ⟨fun _ => (hu t).contDiffAt,fun x => (he x t).1⟩
  let m := fun t => ∫ z, weight ε p z * ⟪basis p i,z.val⟫ * u t z.val ∂area 2
  have hm (t : Icc (0:ℝ) T) : HasDerivWithinAt m (proj ε p h i) (Icc 0 T) t := by
    have hl (z : Directions 2) :
        L (A.G ε) (base ε p) (fun v => ⟪basis p i,v⟫) z = 0 * ⟪basis p i,z.val⟫ :=
      (translation hε hx (A.operator hε) p.2 (basis p i) z).trans (zero_mul _).symm
    have hh := moment_deriv hε hx (A.operator hε) (v:=fun v => ⟪basis p i,v⟫)
      (fun _ => contDiffAt_const.inner ℝ contDiffAt_id) hl ht hc
      (fun r z => by
        have hv := (he z r).2
        rw [hb,space_slabMk] at hv
        exact hv) t
    rw [zero_mul,zero_add] at hh
    exact hh
  have hz : m 0 = 0 := by simp [m,h₀]
  have hs := scalar_linear hT hm (Spectrum.t₁ hT)
  rw [hz,zero_add] at hs
  rw [Chart.moment_apply hα hα₁.le hp]
  simp_rw [Chart.value_rep (ht _)]
  exact hs

end Force
end Time

end Orlicz.Counter
