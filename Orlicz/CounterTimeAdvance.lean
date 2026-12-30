import Orlicz.CounterTimeUsable
import Orlicz.CounterVolSegment

/-! # The finite-time step in the translation coordinates -/

noncomputable section

open Set Metric Filter Topology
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

variable {α : ℝ≥0} {T : ℝ} {n : ℕ}

open MeasureTheory ParabolicCurvature ParabolicCurvature.Evolution
open Spectrum (t₁)

variable {ε K M D L r ρ δ E : ℝ} {F : ℝ → Pair} {p : ℝ × ℝ}
    {A : Plan α T} {C : Chart.Implicit α 0} {hT : 0 < T}
    {P : Jets 2 α T → Round 2 α T} {m : ℕ} {s : State α}


theorem init_cont (ε : ℝ) :
    Continuous (fun s : State α => init (T:=T) ε s) :=
  Static.continuous.comp (((continuous_snd.fst.smul
    ((Chart.lift_p_smooth α ε).continuous.comp continuous_fst))).add continuous_snd.snd)

theorem trace_bound (t : Icc (0:ℝ) T) (b : Jets n α T) : ‖trace t b‖ ≤ ‖b‖ :=
  ((trace t).le_of_opNorm_le (norm_trace t) b).trans_eq (one_mul _)

def endpoint (C : Chart.Implicit α 0) (hT : 0 < T) (ε : ℝ) (p : ℝ × ℝ) (b : Jets 2 α T) :=
  C.chart ε p (trace (t₁ hT) b)

def differential (hT : 0 < T) (ε : ℝ) (p : ℝ × ℝ) : Jets 2 α T →L[ℝ] State α :=
  (Chart.tangent α ε p).comp (trace (t₁ hT))

theorem differential_bound (h : C.Bounds ε p K r) :
    ‖differential (α:=α) hT ε p‖ ≤ K := by
  apply ((Chart.tangent α ε p).opNorm_comp_le _).trans
  exact (mul_le_of_le_one_right (norm_nonneg _) (norm_trace _)).trans h.tangent_le

theorem endpoint_linear (h : C.Bounds ε p K r) {b : Jets 2 α T} (hb : ‖b‖ ≤ r) :
    ‖endpoint C hT ε p b - ((p,0,0) + differential hT ε p b)‖ ≤ K * ‖b‖^2 := by
  have hh := trace_bound (t₁ hT) b
  exact (h.error _ (hh.trans hb)).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hh _) ((norm_nonneg _).trans h.tangent_le))

namespace Ready

variable (H : Ready A C hT ε P F K r m s)

include H

theorem solved : Solved P (A.Z (ε,s.1)) (A.B (ε,s.1)) (A.W (ε,s.1)) (init ε s)
    K (err (m+2) s.1.1) (outJet A ε P K m s) :=
  H.available.solved

theorem out_bound : ‖outJet A ε P K m s‖ ≤ r := H.solved.size.trans H.ball

theorem estimate (hα : 0 < α) (hα₁ : α < 1) (hε : Small ε) :
    Estimates s.1 s.2.1 s.2.2 (velocity ε F s.1) T (totalBound K) (err m s.1.1)
      (err (m+2) s.1.1) (advance A C hT ε P K m s) := by
  obtain ⟨hr,hs,hp⟩ := H.admissible
  have he := tangent_evolution hα hα₁ hT A hε H.radial H.chart.valid.good H.acts H.solve
    s.2.1 s.2.2 hr hp
  have hv := H.contraction s.2.2 hr hs hp
  exact H.solved.estimates H.available.bounds H.available.scales
    (differential_bound (hT:=hT) H.chart) (endpoint_linear (hT:=hT) H.chart H.out_bound)
    he hv H.projected

theorem evolution (hα : 0 < α) (hα₁ : α < 1) (hε : Small ε) (hF : Perturbation F) :
    let out := advance A C hT ε P K m s
    Time.admissible ε out.1 out.2.2 ∧ Segment α (actual (A.G ε) (Counter.speed F)) T
      (Time.support ε s) (Time.support ε out) ε s.1 (totalBound K * err (m+2) s.1.1) := by
  obtain ⟨hs,hg⟩ := segment (A:=A) (s:=s) hα hα₁ hT hε hF H.admissible H.chart H.acts
    H.solve H.solved (H.inside _ H.out_bound) H.ball
  obtain ⟨Y,u,h₀,h₁,hb,hi,hc,he⟩ := hg
  have hm := mul_le_mul_of_nonneg_right (radius_le H.available.bounds.constant)
    (H.available.bounds.nonneg.trans H.available.scales)
  exact ⟨hs,Y,u,h₀,h₁,fun t x => (hb t x).trans hm,hi,hc,he⟩

end Ready

theorem continuous_advance {S : Set (State α)} (H : ∀ s ∈ S, Ready A C hT ε P F K r m s) :
    ContinuousOn (advance A C hT ε P K m) S := by
  have hc : Continuous (fun s : State α => (ε,s.1)) := continuous_const.prodMk continuous_fst
  have hb : ContinuousOn (outJet A ε P K m) S :=
    continuous_result (P:=P) (z:=fun s => A.Z (ε,s.1)) (D:=fun s => A.B (ε,s.1))
      (W:=fun s => A.W (ε,s.1)) (q:=init ε) (d:=fun s => err m s.1.1)
      (e:=fun s => err (m+2) s.1.1) (S:=S) (K:=K) (fun s hs => (H s hs).available)
      (A.smooth.continuous.comp hc).continuousOn (A.cont.comp hc).continuousOn
      (fun s hs => ((H s hs).cont.comp (f:=fun s:State α => (ε,s.1))
        hc.continuousAt).continuousWithinAt) (init_cont ε).continuousOn
  have ht : ContinuousOn (fun s => (s.1,trace (t₁ hT) (outJet A ε P K m s))) S :=
    continuous_fst.continuousOn.prodMk ((trace _).continuous.comp_continuousOn hb)
  intro s hs
  have hg := (H s hs).chart.chart_continuous
    ((trace_bound (t₁ hT) _).trans (H s hs).out_bound)
  exact hg.comp_continuousWithinAt (f:=fun s => (s.1,trace (t₁ hT) (outJet A ε P K m s)))
    (ht s hs)

theorem ready_map {a l : ℝ} (hα : 0 < α) (hα₁ : α < 1) (hε : Small ε)
    (hF : Perturbation F) (h : ∀ s ∈ tube (admissible ε) a l m, Ready A C hT ε P F K r m s) :
    TimeMap ε a T (totalBound K) m F (actual (A.G ε) (Counter.speed F))
      (advance A C hT ε P K m) l :=
  ⟨continuous_advance h,fun s hs => ((h s hs).evolution hα hα₁ hε hF).1,
    fun s hs => (h s hs).estimate hα hα₁ hε,fun s hs => ((h s hs).evolution hα hα₁ hε hF).2⟩

end Orlicz.Counter.Time
