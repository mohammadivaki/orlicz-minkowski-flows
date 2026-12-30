import Orlicz.ForcedEvolution
/-! The construction extends the short-time argument in
`ParabolicCurvature.ParabolicLocal` and `ParabolicCurvature.Analysis`
to a perturbation of the initial support and a scalar function of time.
The linear solver is frozen at the limiting initial hypersurface. -/

noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff NNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical ChristoffelMinkowski.Short
open TauCeti TauCeti.ParabolicSpaceTime
open ParabolicCurvature.Analysis

namespace Orlicz.Forced

variable {α : ℝ≥0} {T : ℝ} {n : ℕ}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 900000

attribute [local instance] derivativesGroup derivativesSpace bilinearGroup bilinearSpace
  dualGroup dualSpace derivativesFinite

variable {s : Ambient n → ℝ} {G : Point n → ℝ} {U : Set (Point n)}

variable {D : Problem α T G U s} {S : Seed D}
namespace Lift


variable (H : Lift S)

def remainder (H : Lift S) (t : ℝ) (x : Ambient n) :=
  H.u t x - S.d x - t * speed G s x

theorem remainder_zero (x : Ambient n) : H.remainder 0 x = 0 := by
  simp [remainder,H.initial]

theorem remainder_spatial (t : ℝ) (x : Directions n) :
    ContDiffAt ℝ 2 (H.remainder t) x.val :=
  ((H.spatial t x).sub ((S.smooth x).of_le (by simp))).sub
    (contDiffAt_const.mul ((D.speed_cd x).of_le
      (by simp)))

theorem remainder_rate (x : Directions n) (t : Icc (0:ℝ) T) :
    HasDerivWithinAt (fun r => H.remainder r x.val)
      (G (H.Y (slabMk x t)) - speed G s x.val) (Icc 0 T) t := by
  have ha := (hasDerivAt_id' (t:ℝ)).mul_const (speed G s x.val)
  rw [one_mul] at ha
  exact ((H.rate x t).sub_const (S.d x.val)).sub ha.hasDerivWithinAt

theorem remainder_rotate (R : Rotation n) (x : Directions n) (t : Icc (0:ℝ) T) :
    transport R (twist R H.Y - twist R D.Z - twist R S.b) (slabMk x t) =
      delta (H.remainder t ∘ R) x.val := by
  rw [transport,composeField_apply,← map_sub,← map_sub,twist_at,← action_delta]
  congr 1
  let y := rotatePoint R x
  have hs : ContDiffAt ℝ 2 S.d y.val := (S.smooth y).of_le (by simp)
  have hf : ContDiffAt ℝ 2 (fun w => t.val * speed G s w) y.val :=
    contDiffAt_const.mul
      ((D.speed_cd y).of_le (by simp))
  rw [HolderSpace.sub_apply,HolderSpace.sub_apply,H.trace,D.initial,space_slabMk,
    S.value,D.seed_value,shift]
  change data (H.u t) y.val + S.q t • offset y.val - data s y.val -
    (delta (fun w => t.val * speed G s w) y.val + (data S.d y.val - data s y.val) +
      S.q t • offset y.val) = _
  rw [show ∀ a b c d e : Point n, a + b - c - (d + (e-c) + b) = a-e-d from by
    intros; abel,data_eq,data_eq,add_sub_add_left_eq_sub]
  change _ = delta (H.remainder t) y.val
  unfold remainder
  rw [delta_sub ((H.spatial t y).sub hs) hf, delta_sub (H.spatial t y) hs]

theorem rotated_spatial (R : Rotation n) (t : ℝ) (x : Directions n) :
    ContDiffAt ℝ 2 (H.remainder t ∘ R) x.val :=
  (H.remainder_spatial t (rotatePoint R x)).comp x.val (matrixOf R).contDiff.contDiffAt


theorem rotated_response (R : Rotation n) :
    let V := transport R (twist R H.Y - twist R D.Z - twist R S.b)
    let B := D.P (twist R H.Y) - D.P (twist R D.Z)
    D.W (B - fderiv ℝ D.P D.Z V) = V := by
  intro V B
  let g := B - fderiv ℝ D.P D.Z V
  let w := fun r : ℝ => H.remainder r ∘ R
  have he (x : Directions n) (t : Icc (0:ℝ) T) :
      V (slabMk x t) = delta (w t) x.val := H.remainder_rotate R x t
  have hc : Continuous (fun q : Directions n × Icc (0:ℝ) T => w q.2 q.1.val) := by
    apply ((V.continuous.comp continuous_slabMk).fst.snd.fst).congr
    rintro ⟨x,t⟩
    change (V (slabMk x t)).1.2.1 = w t x.val
    rw [he]
    rfl
  have hr (x : Directions n) (t : Icc (0:ℝ) T) :
      HasDerivWithinAt (fun r => w r x.val)
        (ParabolicCurvature.Analysis.rate G s x.val (delta (w t) x.val) + g (slabMk x t)) (Icc 0 T) t := by
    apply (H.remainder_rate (rotatePoint R x) t).congr_deriv
    have hu := D.pointwise (twist R H.Y) H.Y _ _ (twist_at R H.Y x t)
    have hz := D.pointwise (twist R D.Z) D.Z _ _ (twist_at R D.Z x t)
    unfold g B
    rw [HolderSpace.sub_apply,HolderSpace.sub_apply,hu,hz,D.derivative,he,space_slabMk,
      (D.inside H.Y H.mem _).2,(D.inside D.Z (mem_closedBall_self D.scales.Rpos.le) _).2,
      D.initial,space_slabMk]
    unfold ParabolicCurvature.Analysis.speed
    ring
  have hh := D.response_unique (w := w) (F := g)
    (fun _ => H.remainder_zero _) (fun t x => H.rotated_spatial R t x) hc hr
  ext1 q
  exact (by simpa only [slabMk_space_slabTime] using
    (hh q.val.space (slabTime q)).trans (he q.val.space (slabTime q)).symm)


end Lift
end Orlicz.Forced
