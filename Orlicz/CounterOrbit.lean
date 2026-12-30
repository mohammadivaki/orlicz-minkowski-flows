import Orlicz.CounterPassage

/-! # The unmodified orbit of the time map -/

noncomputable section
open Set Filter Topology
open Orlicz.Counter.Time
namespace Orlicz.Counter

set_option maxHeartbeats 600000
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

structure ReturnMap (P : ℝ × ℝ → V →L[ℝ] V) (G : ℝ × ℝ → V → Prop)
    (step : Coordinates V → Coordinates V) (a T r : ℝ) (m : ℕ) : Prop where
  pos : 0 < r
  time : 0 < T
  zero : ∀ p, G p 0
  cont : ContinuousOn step (tube G a r m)
  bounds : ∀ s ∈ tube G a r m, Passage a T m s (step s)
  fixed : ∀ s ∈ tube G a r m, P (step s).1 (step s).2.2 = (step s).2.2
  range : ∀ s ∈ tube G a r m, G (replaceP a (step s).1) (adjust P a m (step s)).2.2
  projection : ∀ s ∈ tube G a r m, ContinuousAt P (replaceP a (step s).1)
  variation : ∀ s ∈ tube G a r m, ‖P (replaceP a (step s).1) - P (step s).1‖ ≤ 1

namespace ReturnMap
variable {a T r : ℝ} {m : ℕ} {G : ℝ × ℝ → V → Prop} {P : ℝ × ℝ → V →L[ℝ] V}
    {step : Coordinates V → Coordinates V} (R₀ : ReturnMap P G step a T r m)
include R₀

theorem adjusted : MapsTo (adjust P a m ∘ step) (tube G a r m) (tube G a r m) := by
  intro s hs
  have h := R₀.bounds s hs
  refine ⟨⟨h.positive,h.decreases.le.trans hs.1.2⟩,?_,
    scaled_mem (err_pos _ h.positive) (clip_mem _),?_,R₀.range s hs⟩
  · simp only [Function.comp_apply,adjust,replaceP,add_sub_cancel_left]
    exact scaled_mem (ell_pos _) (clip_mem _)
  have he := (P (replaceP a (step s).1) - P (step s).1).le_of_opNorm_le
    (R₀.variation s hs) (step s).2.2
  change ‖P (replaceP a (step s).1) (step s).2.2 - P (step s).1 (step s).2.2‖ ≤ 1 * ‖(step s).2.2‖ at he
  rw [R₀.fixed s hs,one_mul] at he
  exact (norm_le_norm_sub_add (P (replaceP a (step s).1) (step s).2.2) (step s).2.2).trans
    ((add_le_add (he.trans h.stable) h.stable).trans_eq (add_halves _))

theorem shooting : Shooting (tube G a r m) (initial a r m) step (normalize a m)
    (normalize a m ∘ step) (adjust P a m ∘ step) := by
  have he (s) (hs : s ∈ tube G a r m) :=
    normalize_adjust P a m (R₀.bounds s hs).positive
  refine ⟨?_,initial_mem R₀.pos R₀.zero,fun q _ => normalize_initial R₀.pos a m q,?_,
    fun _ hs => (normalize_cont a m hs.1.1).continuousWithinAt,?_,
    R₀.adjusted,he,fun s hs hq => adjust_same (R₀.bounds s hs).positive hq (R₀.fixed s hs),
    ?_,?_⟩
  · unfold initial
    fun_prop
  · exact fun s hs => (normalize_cont a m (R₀.bounds s hs).positive).comp_continuousWithinAt
      (R₀.cont s hs)
  · exact fun s hs => (adjust_cont (R₀.bounds s hs).positive (R₀.projection s hs) m
      (s := step s)).comp_continuousWithinAt (R₀.cont s hs)
  · intro s hs h
    rw [Function.comp_apply,he _ hs]
    exact face_fixed (ell_pos _) (ell_pos _) h (R₀.bounds s hs).angular
  · intro s hs h
    rw [Function.comp_apply,he _ hs]
    exact face_fixed (err_pos _ hs.1.1) (err_pos _ (R₀.bounds s hs).positive) h
      (R₀.bounds s hs).unstable

theorem orbit :
    ∃ c : ℕ → Coordinates V, (c 0).2.2 = 0 ∧ (∀ i, c i ∈ tube G a r m) ∧
      (∀ i, c (i+1) = step (c i)) ∧ RadialSteps T (fun i => (c i).1.1) := by
  obtain ⟨q,_,h⟩ := R₀.shooting.select
  let c (i : ℕ) := step^[i] (initial a r m q)
  have he (i) : c (i+1) = step (c i) := Function.iterate_succ_apply' _ _ _
  have hb (i) : Passage a T m (c i) (c (i+1)) := by
    rw [he]
    exact R₀.bounds _ (h i)
  exact ⟨c,rfl,h,he,R₀.time,fun i => (h i).1.1,fun i => (hb i).lower,fun i => (hb i).upper⟩

end ReturnMap
end Orlicz.Counter
