import Orlicz.CounterTimeAdvance
import Orlicz.CounterChartTube

/-! # The finite-time map for every sufficiently small perturbation -/

noncomputable section

open Set Metric Filter Topology
open scoped NNReal

namespace Orlicz.Counter.Time

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000

theorem time_maps {α : ℝ≥0} (hα : 0 < α) (hα₁ : α < 1) : TimeMaps α := by
  obtain ⟨T,hT,A,h₁,h₂,hs⟩ := contracting_plan hα hα₁
  obtain ⟨C⟩ := Chart.implicit_exists hα hα₁.le origin_small
  refine ⟨T,h₁,h₂,?_⟩
  filter_upwards [eventually_small,zones A C hα hα₁ hT hs] with ε hε he
  obtain ⟨M,r,ρ,_,hr,hr',hl,hz⟩ := he
  filter_upwards [tube_uniform (α:=α) (ε:=ε) hz] with a ha
  intro F hF hd
  obtain ⟨P,L,hP⟩ := hl F hF
  obtain ⟨D,m,_,hD⟩ := scales hF hd
  obtain ⟨K,hK⟩ := constants M D L
  refine ⟨m,totalBound K,actual (A.G ε) (Counter.speed F),advance A C hT ε P K m,
    totalBound_pos hK.positive,actual_operator (A.operator hε) (speed_smooth hF),?_⟩
  filter_upwards [ha m _ (small_radius hD K hr)] with l h
  apply ready_map (r:=r) hα hα₁ hε hF
  intro s hs
  obtain ⟨hz,ht⟩ := h s hs
  exact hz.ready hε hα hF ht hK hP hr hr' hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2

end Orlicz.Counter.Time
