import Orlicz.CounterChartImplicit

/-! # A quadratic estimate on one neighborhood in a normed vector space -/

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

theorem uniform_taylor {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {z : E} (h : ContDiffAt ℝ 2 f z) :
    ∃ K r : ℝ, 1 ≤ K ∧ 0 < r ∧ ∀ x ∈ ball z r, ∀ b : E, ‖b‖ ≤ r →
      ‖f (x+b) - (f x + fderiv ℝ f x b)‖ ≤ K * ‖b‖^2 := by
  obtain ⟨K,U,hU,hK⟩ := (h.fderiv_right (m:=1) (by decide)).exists_lipschitzOnWith
  have hd : ∀ᶠ x in 𝓝 z, DifferentiableAt ℝ f x :=
    (h.eventually (by simp)).mono fun _ hh => hh.differentiableAt (by decide)
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp
    (inter_mem hU (show {x | DifferentiableAt ℝ f x} ∈ 𝓝 z from hd))
  refine ⟨max 1 (K:ℝ),r/2,le_max_left _ _,half_pos hr,?_⟩
  intro x hx b hb
  have ht : closedBall x ‖b‖ ⊆ ball z r := by
    intro w hw
    rw [mem_ball] at hx ⊢
    rw [mem_closedBall] at hw
    exact (dist_triangle w x z).trans_lt (by linarith)
  have hy : x+b ∈ closedBall x ‖b‖ := by simp [mem_closedBall,dist_eq_norm]
  have hx' := mem_closedBall_self (x:=x) (norm_nonneg b)
  have hh : ∀ w ∈ closedBall x ‖b‖,
      ‖fderiv ℝ f w - fderiv ℝ f x‖ ≤ (K:ℝ) * ‖b‖ := by
    intro w hw
    rw [← dist_eq_norm]
    exact (hK.dist_le_mul w (hs (ht hw)).1 x (hs (ht hx')).1).trans
      (mul_le_mul_of_nonneg_left (mem_closedBall.mp hw) K.coe_nonneg)
  have ha := (convex_closedBall x ‖b‖).norm_image_sub_le_of_norm_fderiv_le'
    (fun _ hw => (hs (ht hw)).2) hh hx' hy
  rw [add_sub_cancel_left,← sub_add_eq_sub_sub] at ha
  rw [pow_two,← mul_assoc]
  exact ha.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)) (norm_nonneg _))

end Chart

end Orlicz.Counter.Time
