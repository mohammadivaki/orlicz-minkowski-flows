import Orlicz.CounterClassical
import Orlicz.CounterTrack

/-! # The prescribed initial support and the smooth solution -/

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



variable {α : ℝ≥0} {T s : ℝ} {X : Path 2} {G : Point 2 → ℝ}
    {f₀ : Profile 2} {ϕ : ℝ → ℝ}

variable {ε a D r : ℝ} {m : ℕ} {F : ℝ → Pair} {step : State α → State α}

theorem initial_surface (hα : 0 < α) (hα₁ : α < 1) (hT : 0 < T)
    {z : State α} (hw : z.2.2 = 0)
    {c : Profile 2} {d : ℝ} (h : Segment α G T (support ε z) c ε z.1 d) :
    ∃ M : Surface 2, M.h = support ε z ∧ M.h = (1+z.2.1) • Hp ε z.1.1 z.1.2 := by
  obtain ⟨Y,u,hu,_,_,hy,hc,he⟩ := h
  let v (x : Ambient 2) := (1+z.2.1) * base ε z.1 x
  have hv : Newton.Smooth v := fun x => contDiffAt_const.mul (base_smooth _ _ x)
  have hh (x : Directions 2) : support ε z x = v x.val := by
    rw [support,hw,add_zero,map_smul,add_apply,smul_apply,
      Chart.value_rep (Chart.lift_rep hα hα₁.le _ _),smul_eq_mul]
    change base ε z.1 x.val + _ = (1+z.2.1)*base ε z.1 x.val
    ring
  let t : Icc (0:ℝ) T := ⟨0,le_rfl,hT.le⟩
  have hi (x : Directions 2) : data v x.val ∈ rootDomain 2 := by
    have hg : data (u 0) x.val ∈ rootDomain 2 := (he x t).1 ▸ hy _
    have hd := delta_congr (hc t x) ((hv x).of_le (by simp))
      (fun y => (hu y).trans (hh y))
    rw [Analysis.data_eq] at hg ⊢
    rw [← hd]
    exact hg
  obtain ⟨M,hM⟩ := Scalar.model hv hi
  refine ⟨M,ContinuousMap.ext fun x => (hM x).1.trans (hh x).symm,ContinuousMap.ext fun x => ?_⟩
  exact (hM x).1

theorem orbit_tracks (A : Scalar.Operator (f ε) (Counter.speed F) G)
    (B : TimeMap ε a T D m F G step r) {c : ℕ → State α}
    (hc : ∀ i, c i ∈ tube (admissible ε) a r m)
    (hs : ∀ i, c (i+1) = step (c i)) (hx : RadialSteps T (fun i => (c i).1.1))
    (hd : X.D = Ici 0) (hn : X.Local) (H : X.SmoothTime)
    (he : ∀ t ∈ X.D, ∀ u, HasDerivWithinAt (fun z => X.h z u)
      (X.v (f ε) (Counter.speed F) t u) X.D t)
    (hi : X.h 0 = support ε (c 0)) :
    Tracks X ε a T (fun i => (c i).1.1) (fun i => (c i).1.2) := by
  have ht := hx.time
  have start (i : ℕ) : X.h (i*T) = support ε (c i) := by
    induction i with
    | zero => simpa using hi
    | succ i ih =>
      rw [hs,Nat.cast_succ,add_mul,one_mul]
      exact (compare A hd hn H he (by positivity) ht (B.segment _ (hc i)) ih).1
  refine ⟨hx,fun i => (hc i).2.1,fun i => D*err (m+2) (c i).1.1,?_,?_⟩
  · simpa only [Function.comp_apply,mul_zero] using ((err_tendsto (m+2)).comp hx.limit).const_mul D
  · intro i
    exact (compare A hd hn H he (by positivity) ht (B.segment _ (hc i)) (start i)).2

end Orlicz.Counter.Time
