import Orlicz.ForcedSpatial
import Orlicz.NormalizedShortTime

/-! # Continuity of the spatial derivatives up to the initial time

The solution, viewed as a function of the normal direction with values
in continuous paths, is smooth. The time factor and the homogeneous
extension preserve the joint continuity of its spatial derivatives.
-/

noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff NNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical ChristoffelMinkowski.Short
open TauCeti TauCeti.ParabolicSpaceTime
open ParabolicCurvature.Analysis
open LabelFlow Continuation

namespace Orlicz.Forced

variable {α : ℝ≥0} {T : ℝ} {n : ℕ}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 900000

attribute [local instance] derivativesGroup derivativesSpace bilinearGroup bilinearSpace
  dualGroup dualSpace derivativesFinite

variable {s : Ambient n → ℝ} {G : Point n → ℝ} {Ω : Set (Point n)}
variable {D : Problem α T G Ω s} {S : Seed D}

theorem Lift.spatial_regular (H : Lift S) {η : C(Icc (0:ℝ) T,ℝ)}
    (hq : ∀ t : Icc (0:ℝ) T, HasDerivAt S.q (1-η t) t)
    (Y : ℝ → Surface n)
    (hv : ∀ t : Icc (0:ℝ) T, ∀ x : Directions n,
      (Y t).h x = Real.exp (S.q t) * H.normalized t x.val) :
    Mixed 0 T (offZero n) (Nonlocal.supportPath Y) := by
  have hc : ContDiffOn ℝ ∞ H.path (offZero n) := by
    intro x hx
    apply ContDiffAt.contDiffWithinAt
    apply ((H.smooth_path ⟨_,unit_mem hx⟩).comp x (unit_smooth hx)).congr_of_eventuallyEq
    filter_upwards [(offZero_open n).mem_nhds hx] with y hy
    ext t
    rw [H.path_value,Function.comp_apply,H.path_value,H.normalized_value _ ⟨_,unit_mem hy⟩]
    simp [Lift.normalized,directionOf,show y ≠ 0 from hy]
  have h := Mixed.of_continuousMap (offZero_open n) hc H.path_value
  have ht : ContDiffOn ℝ ((0:ℕ∞) : WithTop ℕ∞) (fun t => Real.exp (S.q t)) (Icc 0 T) := by
    rw [WithTop.coe_zero,contDiffOn_zero]
    exact fun t ht => (Real.continuous_exp.continuousAt.comp (hq ⟨t,ht⟩).continuousAt).continuousWithinAt
  have hn : Mixed 0 T (offZero n) (fun _ x => ‖x‖) :=
    Mixed.fixed (offZero_open n) (fun _ hx => (contDiffAt_norm ℝ hx).contDiffWithinAt)
  have hj := hn.mul ((Mixed.time (offZero_open n) ht).mul h)
  have he (t : ℝ) (ht : t ∈ Icc 0 T) :
      Nonlocal.supportPath Y t = fun x => ‖x‖ * (Real.exp (S.q t) * H.normalized t x) := by
    funext x
    by_cases hx : x = 0
    · simp [hx,Nonlocal.supportPath,Spherical.extend]
    rw [Nonlocal.supportPath_radial Y t x hx,hv ⟨t,ht⟩,H.normalized_value]
    simp [Lift.normalized,directionOf,hx]
  refine ⟨hj.domain,fun t ht => ?_,fun m => ?_⟩
  · rw [he t ht]
    exact hj.slices t ht
  apply (hj.jets m).congr
  intro p hp
  rw [he _ hp.1]

end Orlicz.Forced
