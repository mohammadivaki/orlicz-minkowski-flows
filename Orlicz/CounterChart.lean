import Orlicz.CounterChartUniform
import Orlicz.CounterChartRepresentative

/-! # The translation chart and the stable projection for the time map -/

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

theorem P_continuous (α : ℝ≥0) (h : Good ε p) : ContinuousAt (P α ε) p :=
  (P_smooth α h).continuousAt.comp (f:=fun q => (ε,q))
    (continuousAt_const.prodMk continuousAt_id)

theorem projection_near (α : ℝ≥0) (hε : Small ε) :
    ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), Good ε p ∧ ContinuousAt (P α ε) p ∧
      ‖P α ε p - P α ε 0‖ ≤ 1/2 := by
  have hc := (P_continuous α (good_origin hε)).sub
    (continuousAt_const (y:=P α ε 0))
  have hz : ‖P α ε 0 - P α ε 0‖ < 1/2 := by simp
  filter_upwards [(good_origin hε).near_p,hc.norm.eventually (gt_mem_nhds hz)] with p hp hh
  exact ⟨hp,P_continuous _ hp,hh.le⟩

theorem projection_variation (α : ℝ≥0) (hε : Small ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ p ∈ ball (0:ℝ × ℝ) r, Good ε p ∧ ContinuousAt (P α ε) p ∧
      ∀ q ∈ ball (0:ℝ × ℝ) r, ‖P α ε p - P α ε q‖ ≤ 1 := by
  obtain ⟨r,hr,hh⟩ := Metric.mem_nhds_iff.mp (projection_near α hε)
  refine ⟨r,hr,fun p hp => ⟨(hh hp).1,(hh hp).2.1,fun q hq => ?_⟩⟩
  apply (norm_sub_le_norm_sub_add_norm_sub _ (P α ε 0) _).trans
  rw [norm_sub_rev (P α ε 0)]
  exact (add_le_add (hh hp).2.2 (hh hq).2.2).trans_eq (add_halves _)

theorem write_value (ha : 0 < α) (ha' : α ≤ 1) (ε : ℝ) (s : Coordinates (Space 2 α)) :
    value α (write α ε s) =
      Hp ε s.1.1 s.1.2 + value α (s.2.1 • lift α ε s.1 + s.2.2) := by
  rw [write,map_add,value_lift ha ha']

namespace Implicit

variable {δ K r : ℝ} {C : Implicit α δ}

theorem Bounds.mono (h : C.Bounds ε p K r) {L t : ℝ} (hL : K ≤ L) (ht : t ≤ r) :
    C.Bounds ε p L t :=
  ⟨h.valid,h.tangent_le.trans hL,fun b hb => h.local_data b (hb.trans ht),
    fun b hb => (h.error b (hb.trans ht)).trans
      (mul_le_mul_of_nonneg_right hL (sq_nonneg _))⟩

theorem Bounds.chart_continuous (h : C.Bounds ε p K r) (hb : ‖b‖ ≤ r) :
    ContinuousAt (fun z : (ℝ × ℝ) × Space 2 α => C.chart ε z.1 z.2) (p,b) := by
  have hd : Continuous (fun z : (ℝ × ℝ) × Space 2 α => (ε,lift α ε z.1 + z.2)) :=
    continuous_const.prodMk (((lift_p_smooth α ε).continuous.comp continuous_fst).add continuous_snd)
  let E := fun z : (ℝ × ℝ) × Space 2 α => (ε,lift α ε z.1 + z.2)
  have he : ContinuousAt C.readAll (E (p,b)) := (h.local_data b hb).read_smooth.continuousAt
  have hh := he.comp (g:=C.readAll) (f:=E) (hd.continuousAt (x:=(p,b)))
  exact hh

theorem Bounds.recover (h : C.Bounds ε p K r) (hb : ‖b‖ ≤ r) :
    write α ε (C.chart ε p b) = lift α ε p + b :=
  (h.local_data b hb).recover

attribute [local irreducible] P

theorem Bounds.fixed (h : C.Bounds ε p K r) (ha : 0 < α) (ha' : α ≤ 1) (hε : Small ε)
    (hb : ‖b‖ ≤ r) :
    P α ε (C.chart ε p b).1 (C.chart ε p b).2.2 = (C.chart ε p b).2.2 :=
  by
    let v := lift α ε p + b
    let q := C.param (ε,v)
    have hg : Good ε q := (h.local_data b hb).2.1
    dsimp only [chart,read]
    exact P_idem ha ha' hε hg (v - lift α ε q)

theorem chart_rep (C : Implicit α δ) (ha : 0 < α) (ha' : α ≤ 1) (ε : ℝ)
    (p : ℝ × ℝ) (hb : Represents b w) :
    ∃ v, Represents (C.chart ε p b).2.2 v :=
  by
    let q := C.param (ε,lift α ε p + b)
    have hh := P_rep ha ha' ε q
      (((lift_rep ha ha' ε p).add hb).sub (lift_rep ha ha' ε q))
    dsimp only [chart,read]
    exact ⟨_,hh⟩

end Implicit

end Chart

end Orlicz.Counter.Time
