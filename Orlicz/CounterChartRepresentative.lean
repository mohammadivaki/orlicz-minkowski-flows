import Orlicz.CounterChartRead

/-! # The stable projection preserves spatial smoothness -/

noncomputable section

open Set Metric Filter Topology MeasureTheory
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

variable {α : ℝ≥0} {ε : ℝ} {p : ℝ × ℝ} {b : Space 2 α} {w : Ambient 2 → ℝ}

namespace Chart

def translationMode (p q : ℝ × ℝ) (u : Ambient 2) :=
  q.1 * ⟪basis p 0,u⟫ + q.2 * ⟪basis p 1,u⟫

theorem translationMode_smooth (p q : ℝ × ℝ) : Newton.Smooth (translationMode p q) :=
  fun _ => (contDiffAt_const.mul (contDiffAt_const.inner ℝ contDiffAt_id)).add
    (contDiffAt_const.mul (contDiffAt_const.inner ℝ contDiffAt_id))

theorem dirs_rep (ha : 0 < α) (ha' : α ≤ 1) (p q : ℝ × ℝ) :
    Represents (dirs α p q) (translationMode p q) :=
  ((dir_rep ha ha' p 0).smul q.1).add ((dir_rep ha ha' p 1).smul q.2)

def project (ε : ℝ) (p : ℝ × ℝ) (b : Space 2 α) (w : Ambient 2 → ℝ) (u : Ambient 2) :=
  w u - translationMode p (center α ε p b) u - positive α ε p b * base ε p u

theorem project_smooth (ε : ℝ) (p : ℝ × ℝ) (b : Space 2 α) (hw : Newton.Smooth w) :
    Newton.Smooth (project ε p b w) :=
  fun u => ((hw u).sub (translationMode_smooth _ _ u)).sub (contDiffAt_const.mul (base_smooth _ _ u))

theorem P_rep (ha : 0 < α) (ha' : α ≤ 1) (ε : ℝ) (p : ℝ × ℝ) (hb : Represents b w) :
    Represents (P α ε p b) (project ε p b w) := by
  rw [P_apply]
  exact (hb.sub (dirs_rep ha ha' _ _)).sub ((lift_rep ha ha' _ _).smul _)

theorem P_smooth_rep (ha : 0 < α) (ha' : α ≤ 1) (ε : ℝ) (p : ℝ × ℝ)
    (hb : Represents b w) (hw : Newton.Smooth w) :
    ∃ v, Represents (P α ε p b) v ∧ Newton.Smooth v :=
  ⟨_,P_rep ha ha' ε p hb,project_smooth _ _ _ hw⟩

theorem write_rep (ha : 0 < α) (ha' : α ≤ 1) (ε : ℝ) (p : ℝ × ℝ) (β : ℝ)
    (hb : Represents b w) :
    Represents (write α ε (p,β,b)) (fun u => base ε p u + (β * base ε p u + w u)) :=
  (lift_rep ha ha' ε p).add (((lift_rep ha ha' ε p).smul β).add hb)

theorem write_smooth_rep (ha : 0 < α) (ha' : α ≤ 1) (ε : ℝ) (p : ℝ × ℝ) (β : ℝ)
    (hb : Represents b w) (hw : Newton.Smooth w) :
    ∃ v, Represents (write α ε (p,β,b)) v ∧ Newton.Smooth v :=
  ⟨_,write_rep ha ha' ε p β hb, fun u =>
    (base_smooth ε p u).add ((contDiffAt_const.mul (base_smooth ε p u)).add (hw u))⟩

theorem read_smooth_rep {δ : ℝ} (C : Implicit α δ) (ha : 0 < α) (ha' : α ≤ 1) (ε : ℝ)
    (hb : Represents b w) (hw : Newton.Smooth w) :
    ∃ v, Represents (C.read ε b).2.2 v ∧ Newton.Smooth v :=
  P_smooth_rep ha ha' ε (C.param (ε,b)) (hb.sub (lift_rep ha ha' _ _))
    (fun u => (hw u).sub (base_smooth _ _ u))

end Chart

end Orlicz.Counter.Time
