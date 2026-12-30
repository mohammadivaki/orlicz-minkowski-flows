import ChristoffelMinkowski.LabelFlowMotion

/-! # A single family of labels for all nonnegative times

We apply ChristoffelMinkowski.LabelFlow.cutoff_exists on compact time
intervals. On their intersection the flows starting on the sphere coincide
by Cutoff.flow_eventuallyEq. Radial extension of the resulting labels yields
a smooth ambient map near every spacetime point on the sphere.
-/

noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace Orlicz

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 650000

variable {n : ℕ} {a t : ℝ}

open LabelFlow Continuation

namespace Lift

variable {v : ℝ → Ambient n → Ambient n} {b : ℝ}

private def shorter (A : Cutoff v b 0) (h : a ≤ b) : Cutoff v a 0 :=
  { A with agrees := fun t ht => A.agrees t ⟨ht.1,ht.2.trans h⟩ }

private theorem compatible (A : Cutoff v a 0) (B : Cutoff v b 0) (ht : 0 ≤ t)
    (ha : t ≤ a) (hb : t ≤ b) (y : Directions n) :
    A.sphereFlow 0 t y = B.sphereFlow 0 t y := by
  let C := shorter A (min_le_left a b)
  let D := shorter B (min_le_right a b)
  exact Subtype.ext (C.flow_eventuallyEq D ⟨ht,le_min ha hb⟩ y).eq_of_nhds

structure Trajectories (v : ℝ → Ambient n → Ambient n) where
  ν : ℝ → Directions n → Directions n
  M : ℝ → Ambient n → Ambient n
  start : ∀ y, ν 0 y = y
  value : ∀ t, ∀ y : Directions n, M t y.val = (ν t y).val
  labels : ∀ t, 0 ≤ t → ∃ g, Labels g (ν t)
  smooth : ∀ t, 0 ≤ t → ∀ y : Directions n, ContDiffAt ℝ ∞ M.uncurry (t,y.val)
  equation : ∀ t, 0 ≤ t → ∀ y : Directions n,
    HasDerivAt (fun r => M r y.val) (v t (ν t y).val) t

theorem trajectories (hv : ∀ t x, ⟪x,v t x⟫ = 0)
    (hs : ∀ t, 0 ≤ t → ∀ u : Directions n, ContDiffAt ℝ ∞ v.uncurry (t,u.val)) :
    Nonempty (Trajectories v) := by
  have hc (a : ℝ) : ∀ t ∈ Icc 0 a, ∀ u : Directions n,
      ContDiffAt ℝ ∞ v.uncurry (t,u.val) := fun t ht => hs t ht.1
  let A (a) := Classical.choice (cutoff_exists hv (hc a) 0)
  let ν (t) := (A (max 1 t)).sphereFlow 0 t
  let M (t) (w : Ambient n) := (ν t (directionOf w)).val
  have he (t) (ht : 0 ≤ t) : ∃ a : ℝ, t ∈ Icc 0 a ∧
      ∀ᶠ r in 𝓝 t, ν r = (A a).sphereFlow 0 r := by
    rcases ht.eq_or_lt with h|h
    · subst t
      refine ⟨1,⟨le_rfl,zero_le_one⟩,?_⟩
      filter_upwards [gt_mem_nhds (zero_lt_one : (0:ℝ) < 1)] with r hr
      unfold ν
      rw [max_eq_left (show r ≤ 1 from hr.le)]
    refine ⟨t+1,⟨ht,(lt_add_one _).le⟩,?_⟩
    filter_upwards [Ioo_mem_nhds h (lt_add_one t)] with r hr
    exact funext fun y => compatible _ _ hr.1.le (le_max_right _ _) hr.2.le y
  have hm (t) (y : Directions n) : M t y.val = (ν t y).val := by
    simp only [M,direction_unit]
  refine ⟨ν,M,fun y => Subtype.ext ((A _).start 0 y.val),hm,?_,?_,?_⟩
  · intro t ht
    exact ⟨_,(A _).labels (hc _) hv ⟨ht,le_max_right _ _⟩⟩
  · intro t ht y
    obtain ⟨a,hta,ha⟩ := he t ht
    have hu : ContDiffAt ℝ ∞ unit y.val := unit_smooth (tube_ne (tube_sphere _ y.prop))
    have hg : ContDiffAt ℝ ∞ ((A a).flow 0).uncurry (t,unit y.val) := by
      rw [show unit y.val = y.val by simp [unit]]
      exact (A a).smooth_at (hc _) hv hta y
    apply (hg.comp (f:=fun p : ℝ × Ambient n => (p.1,unit p.2)) (t,y.val)
      (contDiffAt_fst.prodMk (hu.comp (f:=Prod.snd) (t,y.val) contDiffAt_snd))).congr_of_eventuallyEq
    filter_upwards [(continuous_fst.tendsto (t,y.val)).eventually ha,
      (continuous_snd.tendsto (t,y.val)).eventually ((tube_open _).mem_nhds
        (tube_sphere _ y.prop))] with p hp hw
    change (ν p.1 (directionOf p.2)).val = (A a).flow 0 p.1 (unit p.2)
    rw [hp,← directionOf_val hw]
    rfl
  · intro t ht y
    obtain ⟨a,hta,ha⟩ := he t ht
    rw [ha.self_of_nhds]
    apply ((A a).solves hta y).congr_of_eventuallyEq
    filter_upwards [ha] with r hr
    rw [hm,hr]
    rfl

end Lift

end Orlicz
