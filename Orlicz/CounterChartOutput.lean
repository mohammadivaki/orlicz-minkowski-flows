import Orlicz.CounterChart
import Orlicz.CounterTimeMap

/-! # The output of the chart in the reflection class -/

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

theorem symmetric_component (hα : 0 < α) (hα₁ : α < 1) {s : State α}
    (hs : Symmetric (Time.support ε s)) :
    Symmetric (value α s.2.2) := by
  intro u
  have he := hs u
  simp only [Time.support,map_add,map_smul,value_lift hα hα₁.le,_root_.add_apply,
    _root_.smul_apply,Hp_symmetric ε s.1.1 s.1.2 u] at he
  exact add_left_cancel (add_left_cancel he)

namespace Implicit

variable {C : Implicit α 0} {K r : ℝ}

theorem Bounds.valid_output (h : C.Bounds ε p K r) (hα : 0 < α) (hα₁ : α < 1)
    (hε : Small ε) (hb : ‖b‖ ≤ r) (hw : Represents b w)
    (hs : Symmetric fun x => Hp ε p.1 p.2 x + w x.val) :
    admissible ε (C.chart ε p b).1 (C.chart ε p b).2.2 ∧
    ∀ x : Directions 2, Time.support ε (C.chart ε p b) x = Hp ε p.1 p.2 x + w x.val := by
  have he : ⇑(Time.support ε (C.chart ε p b)) =
      (fun x : Directions 2 => Hp ε p.1 p.2 x + w x.val) := by
    funext x
    unfold Time.support
    rw [← write_value hα hα₁.le,h.recover hb,map_add,value_lift hα hα₁.le,
      _root_.add_apply,value_rep hw]
  refine ⟨⟨C.chart_rep hα hα₁.le ε p hw,?_,h.fixed hα hα₁.le hε hb⟩,congrFun he⟩
  apply symmetric_component (ε:=ε) (s:=C.chart ε p b) hα hα₁
  rw [he]
  exact hs

end Implicit

end Chart

end Orlicz.Counter.Time
