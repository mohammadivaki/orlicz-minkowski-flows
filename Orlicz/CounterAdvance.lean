import Orlicz.CounterContract
import Orlicz.CounterTimeCylinder
import Orlicz.CounterChartProjection

/-! # Stability for the nearby translates -/

noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff NNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical ChristoffelMinkowski.Short
open TauCeti TauCeti.ParabolicSpaceTime
open ParabolicCurvature.Analysis


namespace Orlicz.Counter.Time

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 750000

attribute [local instance] derivativesGroup derivativesSpace bilinearGroup bilinearSpace
  dualGroup dualSpace derivativesFinite

open ParabolicCurvature ParabolicCurvature.Evolution


open Chart
variable {α : ℝ≥0} {T : ℝ} {w : Ambient 2 → ℝ} {b : Space 2 α}

theorem projected_rep (hα : 0 < α) (hα₁ : α ≤ 1) (ε : ℝ) (p : ℝ × ℝ)
    (hb : Represents b w) : ∃ v, Represents (Chart.P α ε p b) v := by
  rw [P_apply,dirs_apply]
  exact ⟨_,(hb.sub (((dir_rep hα hα₁ p 0).smul _).add ((dir_rep hα hα₁ p 1).smul _))).sub
    ((lift_rep hα hα₁ ε p).smul _)⟩

namespace Plan

open Spectrum

def advance (A : Plan α T) (hT : 0 < T) (p : Parameter) : Space 2 α →L[ℝ] Space 2 α :=
  (trace (t₁ hT)).comp ((Time.linear (A.B p) (A.W p)).comp
    (Static.comp (Chart.P α p.1 p.2)))

theorem advance_cont (A : Plan α T) (hT : 0 < T) : ContinuousAt (A.advance hT) 0 := by
  have hp : ContinuousAt (fun p : Parameter => Chart.P α p.1 p.2) 0 :=
    (P_smooth α (good_origin small_zero)).continuousAt
  have hw := A.regular.self_of_nhds.1
  have hc : ContinuousAt (fun p : Parameter => Time.linear (A.B p) (A.W p)) 0 :=
    continuousAt_const.add (hw.clm_comp A.cont.continuousAt)
  exact continuousAt_const.clm_comp (hc.clm_comp (continuousAt_const.clm_comp hp))

theorem advance_near (A : Plan α T) (hT : 0 < T) :
    ∀ᶠ p in 𝓝 (0:Parameter), ∀ b : Space 2 α,
      ‖A.advance hT 0 b‖ ≤ ‖b‖/8 → Chart.P α p.1 p.2 b = b →
      ‖trace (t₁ hT) (Time.linear (A.B p) (A.W p) (Static b))‖ ≤ ‖b‖/4 := by
  have hc := (A.advance_cont hT).eventually (Metric.ball_mem_nhds _ (by norm_num : (0:ℝ) < 1/8))
  filter_upwards [hc] with p hp
  intro b hb he
  rw [dist_eq_norm] at hp
  have hh : ‖A.advance hT p b - A.advance hT 0 b‖ ≤ 1/8 * ‖b‖ :=
    (A.advance hT p - A.advance hT 0).le_of_opNorm_le hp.le b
  have hu : A.advance hT p b = trace (t₁ hT) (Time.linear (A.B p) (A.W p) (Static b)) := by
    simp only [advance,ContinuousLinearMap.comp_apply,he]
  rw [← hu]
  linarith [norm_le_norm_sub_add (A.advance hT p b) (A.advance hT 0 b)]

def Contracts (A : Plan α T) (hT : 0 < T) : Prop :=
  ∀ᶠ p in 𝓝 (0:Parameter), ∀ b : Space 2 α, (∃ w, Represents b w) →
    Stable (Chart.value α (Chart.P α 0 0 b)) → Chart.P α p.1 p.2 b = b →
      ‖trace (t₁ hT) (Time.linear (A.B p) (A.W p) (Static b))‖ ≤ ‖b‖/4

theorem select (hα : 0 < α) (hα₁ : α < 1) :
    ∃ (T : ℝ) (hT : 0 < T) (A : Plan α T),
      1 < T ∧ 4 ≤ Real.exp (2*T) ∧ A.Contracts hT := by
  obtain ⟨Q,hQ⟩ := uniform_operator
  obtain ⟨A₁,h₁⟩ := plan_from hα hα₁ zero_lt_one hQ
  let c := (1/8:ℝ)/(‖Chart.P α 0 0‖+1)
  have hc : 0 < c := by unfold c; positivity
  have h₀ := A₁.operator small_zero
  have hr := A₁.regular.self_of_nhds
  obtain ⟨T,ht,hg,he⟩ := contract_time hα hα₁ h₀ (rate_elliptic small_zero x_zero h₀ 0)
    hr.2.2 hr.2.1 hc
  have hT := zero_lt_one.trans ht
  obtain ⟨A,hA⟩ := plan_from hα hα₁ hT hQ
  refine ⟨T,hT,A,ht,hg,?_⟩
  have hh := A.regular.self_of_nhds
  unfold Contracts
  filter_upwards [A.advance_near hT] with p hp
  rintro b ⟨w,hw⟩ hs hb
  apply hp b _ hb
  obtain ⟨v,hv⟩ := projected_rep hα hα₁.le 0 0 hw
  obtain ⟨u,hu,hs'⟩ := homogeneous hv hh.2.2 hh.2.1
  let a := Time.linear (A.B 0) (A.W 0) (Static (Chart.P α 0 0 b))
  have hs₀ : solves (Ref (A₁.G 0)) a u := by
    rw [h₁,← hA]
    exact hs'
  have hu₀ : Stable (fun x => u 0 x.val) := by
    rw [hu]
    have hx : ⇑(Chart.value α (Chart.P α 0 0 b)) = fun x => v x.val :=
      funext (value_rep hv)
    rwa [← hx]
  have hi : trace (t₀ hT) a = Chart.P α 0 0 b := by
    ext x : 1
    have hh' : trace (t₀ hT) a x = delta (u 0) x.val := (hs₀ _).1.2 x
    rw [hh',hu,hv.2]
  have h := he a u hs₀ hu₀ hT
  rw [hi] at h
  refine h.trans ((mul_le_mul_of_nonneg_left ((Chart.P α 0 0).le_of_opNorm_le
    (le_add_of_nonneg_right zero_le_one) _) hc.le).trans_eq ?_)
  rw [← mul_assoc,show c*(‖Chart.P α 0 0‖+1) = 1/8 from div_mul_cancel₀ _ (by positivity)]
  ring

end Plan
end Orlicz.Counter.Time
