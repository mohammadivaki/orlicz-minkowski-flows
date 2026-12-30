import Orlicz.CounterOrbit
import Orlicz.CounterTimeMap
import Orlicz.CounterVol
import Orlicz.CounterChart
import Orlicz.CounterPlan
import Orlicz.CounterChartTube

/-! # The time map and the auxiliary iteration in the shrinking tube -/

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

variable {a C D T d r : ℝ} {m N : ℕ} {F : ℝ → Pair} {G : Point 2 → ℝ}
    {step : State α → State α}

theorem admissible_zero (α : ℝ≥0) (ε : ℝ) (p : ℝ × ℝ) :
    admissible ε p (0 : Space 2 α) := by
  refine ⟨⟨fun _ => 0,fun _ => contDiffAt_const,fun u => ?_⟩,?_,map_zero _⟩
  · rw [HolderSpace.zero_apply,delta_zero]
  · intro u
    rw [map_zero]
    rfl

theorem admissible_project (hα : 0 < α) (hα₁ : α < 1) (hε : Small ε)
    (hb : admissible ε p b) {q : ℝ × ℝ} (h : Chart.Good ε q) :
    admissible ε q (Chart.P α ε q b) := by
  obtain ⟨⟨v,hv⟩,hs,_⟩ := hb
  exact ⟨projected_rep hα hα₁.le ε q hv,hs.project hα hα₁ ε q,
    Chart.P_idem hα hα₁.le hε h b⟩

/-- Both the new and the clipped parameters remain in a common neighborhood
of the origin. No estimate of the derivative of the clipping map is needed. -/
private theorem post_ball {s t : State α} {u : Pair} (hT : 0 < T) (ha : 0 < a)
    (ha' : a < d/4) (hx : s.1.1 < d) (hl : ell s.1.1 < d/4)
    (hy : |s.1.2 - gamma a s.1.1| ≤ ell s.1.1)
    (hv : |u 1| < (d/4)/T) (he : D * err (m+2) s.1.1 ^ 2 < d/4)
    (hp : Passage a T m s t)
    (hh : Estimates s.1 s.2.1 s.2.2 u T D (err m s.1.1) (err (m+2) s.1.1) t) :
    t.1 ∈ ball (0:ℝ × ℝ) d ∧ replaceP a t.1 ∈ ball (0:ℝ × ℝ) d := by
  have ht := hp.positive
  have hr := hp.decreases.trans hx
  have h₁ := tube_gamma ha s.1.1
  have h₂ : |T * u 1| < d/4 := by
    rw [abs_mul,abs_of_pos hT,mul_comm]
    exact (lt_div_iff₀ hT).mp hv
  have h₃ := hh.second.trans_lt he
  have h₄ : |t.1.2| < d := by
    rw [abs_lt] at h₂ h₃ ⊢
    rw [abs_le] at h₁ hy
    constructor <;> linarith
  have h₅ : |(replaceP a t.1).2| < d := by
    apply (abs_add_le _ _).trans_lt
    apply (add_le_add (tube_gamma ha t.1.1)
      (scaled_mem (ell_pos t.1.1) (clip_mem _))).trans_lt
    linarith [ell_mono ht hp.decreases.le]
  constructor
  · rw [mem_ball_zero_iff,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos ht]
    exact max_lt hr h₄
  · rw [mem_ball_zero_iff,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
    exact max_lt (show |t.1.1| < d by rw [abs_of_pos ht]; exact hr) h₅

private theorem step_bounds (hT : 0 < T) (hg : 4 ≤ Real.exp (2*T)) (ha : 0 < a)
    (ha' : a < d/4)
    (ht : ∀ᶠ x in 𝓝[>] (0:ℝ), ∀ y, |y-gamma a x| ≤ ell x →
      Transverse a C N (x,y) (U (Gram ε) (Counter.W ε F) x y))
    (hu : ∀ r : ℝ, 0 < r → ∀ᶠ x in 𝓝[>] (0:ℝ), ∀ y, |y-gamma a x| ≤ ell x →
      |U (Gram ε) (Counter.W ε F) x y 1| < r)
    (hmap : ∀ᶠ r in 𝓝[>] (0:ℝ), TimeMap ε a T D m F G step r) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ s ∈ tube (admissible ε) a r m,
      Passage a T m s (step s) ∧ (step s).1 ∈ ball (0:ℝ × ℝ) d ∧
        replaceP a (step s).1 ∈ ball (0:ℝ × ℝ) d := by
  have hd := ha.trans ha'
  have he := ((err_tendsto (m+2)).pow 2).const_mul D
  norm_num only [zero_pow,mul_zero] at he
  filter_upwards [hmap,tube_all ht,tube_all (hu _ (div_pos hd hT)),
    tube_all (passage (V:=Space 2 α) hT hg a C D m N),
    tube_all (ell_tendsto.eventually (gt_mem_nhds hd)),
    tube_all (he.eventually (gt_mem_nhds hd)),Ioo_mem_nhdsGT (by linarith : 0 < d)]
    with r hm ht' hu' hp hl he' hr
  intro s hs
  have hz := hs.2.1
  have h₁ := ht' _ hs.1 _ hz
  have h₂ := hu' _ hs.1 _ hz
  have h₃ := hm.estimate s hs
  have h₄ := hp _ hs.1 _ _ _ rfl hz hs.2.2.2.1 h₁ h₃
  exact ⟨h₄,post_ball hT ha ha' (hs.1.2.trans_lt hr.2) (hl _ hs.1) hz h₂
    (he' _ hs.1) h₄ h₃⟩

private theorem return_map (hα : 0 < α) (hα₁ : α < 1) (hε : Small ε)
    (hT : 0 < T) (hr : 0 < r)
    (hd : ∀ p ∈ ball (0:ℝ × ℝ) d, Chart.Good ε p ∧ ContinuousAt (Chart.P α ε) p ∧
      ∀ q ∈ ball (0:ℝ × ℝ) d, ‖Chart.P α ε p - Chart.P α ε q‖ ≤ 1)
    (hm : TimeMap ε a T D m F G step r)
    (hs : ∀ s ∈ tube (admissible ε) a r m,
      Passage a T m s (step s) ∧ (step s).1 ∈ ball (0:ℝ × ℝ) d ∧
        replaceP a (step s).1 ∈ ball (0:ℝ × ℝ) d) :
    ReturnMap (Chart.P α ε) (admissible ε) step a T r m := by
  refine ⟨hr,hT,admissible_zero α ε,hm.cont,fun s h => (hs s h).1,
    fun s h => (hm.stable s h).2.2,?_,?_,?_⟩
  · intro s h
    exact admissible_project hα hα₁ hε (hm.stable s h) (hd _ (hs s h).2.2).1
  · exact fun s h => (hd _ (hs s h).2.2).2.1
  · exact fun s h => (hd _ (hs s h).2.2).2.2 _ (hs s h).2.1

theorem shoot (hα : 0 < α) (hα₁ : α < 1) (maps : TimeMaps α) :
    ∃ (ε a T D r : ℝ) (m : ℕ) (F : ℝ → Pair) (G : Point 2 → ℝ) (step : State α → State α),
      Small ε ∧ 0 < ε ∧ 0 < a ∧ a < Real.pi / 2 ∧ r < R ∧ Perturbation F ∧
      Scalar.Operator (f ε) (Counter.speed F) G ∧ TimeMap ε a T D m F G step r ∧
      ReturnMap (Chart.P α ε) (admissible ε) step a T r m ∧
      ∀ x ∈ Ioc 0 r, err (m+2) x < 1/2 := by
  obtain ⟨T,ht,hg,hm⟩ := maps
  have hT := zero_lt_one.trans ht
  obtain ⟨ε,hε,hpos,h₁⟩ := (eventually_small.and
    ((eventually_mem_set.mpr self_mem_nhdsWithin).and hm)).exists
  obtain ⟨d,hd,hπ⟩ := Chart.projection_variation α hε
  obtain ⟨a,ha,h₂,F,C,N,hF,_,hD,htrans,hu⟩ :=
    ((eventually_mem_set.mpr (Ioo_mem_nhdsGT (lt_min (show 0 < d/4 by positivity)
      (half_pos Real.pi_pos)))).and (h₁.and (prescribe_motion hε hpos))).exists
  obtain ⟨m,D,G,step,_,hG,hmap⟩ := h₂ F hF hD
  have hs := step_bounds hT hg ha.1 (lt_min_iff.mp ha.2).1 htrans hu hmap
  obtain ⟨r,hr,h₃,h₄,h₅⟩ :=
    ((eventually_mem_set.mpr (Ioo_mem_nhdsGT (by norm_num [R] : 0 < R))).and
      (hmap.and (hs.and (tube_all ((err_tendsto (m+2)).eventually
        (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))))))).exists
  exact ⟨ε,a,T,D,r,m,F,G,step,hε,hpos,ha.1,(lt_min_iff.mp ha.2).2,hr.2,hF,hG,h₃,
    return_map hα hα₁ hε hT hr.1 hπ h₃ h₄,h₅⟩

end Orlicz.Counter.Time
