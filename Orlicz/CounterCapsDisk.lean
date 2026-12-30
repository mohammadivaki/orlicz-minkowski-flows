import Orlicz.CounterCapsGram
import TauCeti.MeasureTheory.Function.AreaFormula.Integral
import TauCeti.Geometry.Euclidean.Volume.Polar

/-! # The cap integral as an integral on a Euclidean disk -/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace Orlicz.Counter

set_option maxHeartbeats 600000
set_option synthInstance.maxSize 1024

open Metric
open scoped ENNReal

variable {ε : ℝ} {p : Param}

def disk (x : ℝ) : Set Plane := closedBall 0 (Real.sqrt (2*x))

theorem mem_disk {x : ℝ} (hx : 0 ≤ x) (v : Plane) :
    v ∈ disk x ↔ ‖v‖^2 / 2 ≤ x := by
  rw [disk,mem_closedBall,dist_zero_right,Real.le_sqrt (norm_nonneg _) (by positivity)]
  constructor <;> intro h <;> linarith

theorem disk_near {P : Param × Plane → Prop} (hp : ∀ᶠ q in 𝓝 0, P q) :
    ∀ᶠ p in 𝓝 (0 : Param), ∀ z ∈ disk p.1, P (p,z) := by
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp hp
  have hc : Continuous (fun p : Param => Real.sqrt (2*p.1)) := by fun_prop
  filter_upwards [Metric.ball_mem_nhds (0 : Param) hr, (hc.tendsto 0).eventually
    (gt_mem_nhds (by simpa using hr : Real.sqrt (2*(0:Param).1) < r))] with p hp h' z hz
  refine h (mem_ball.mpr ?_)
  rw [Prod.dist_eq, max_lt_iff]
  exact ⟨hp,(mem_closedBall.mp hz).trans_lt h'⟩

theorem cap_near (hε : Small ε) {P : Param × Ambient 2 → Prop}
    (hp : ∀ᶠ q in 𝓝 (0,e 0), P q) :
    ∀ᶠ p in 𝓝 (0 : Param), 0 ≤ p.1 → ∀ u : Directions 2,
      deficit ε p.1 p.2 u < p.1 → P (p,u.val) := by
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp hp
  have h₀ : 0 < R-2*ε := sub_pos.mpr hε.lt
  have hc : Continuous (fun p : Param => e p.2) := e_smooth.continuous.comp continuous_snd
  filter_upwards [Metric.ball_mem_nhds (0 : Param) hr, (hc.tendsto 0).eventually
    (Metric.ball_mem_nhds _ (half_pos hr)), (continuous_fst (Y := ℝ)).continuousAt
      (x := (0 : Param)) |>.eventually
      (gt_mem_nhds (show (0 : Param).1 < (R-2*ε)*(r/2)^2/2 from by change (0:ℝ) < _; positivity))]
      with p hp h₁ h₂ hx u hu
  refine h (mem_ball.mpr ?_)
  rw [Prod.dist_eq, max_lt_iff]
  refine ⟨hp,lt_of_le_of_lt (dist_triangle u.val (e p.2) (e 0)) ?_⟩
  have he : dist u.val (e p.2) ^ 2 = 2 * (1-⟪e p.2,u.val⟫) := by
    rw [dist_eq_norm,norm_sub_sq_real,norm_e,norm_dir,real_inner_comm]
    ring
  have hh : dist u.val (e p.2) < r/2 := by
    apply lt_of_mul_lt_mul_left _ h₀.le
    have hh := (deficit_bound hε p.1 p.2 u).trans_lt hu
    have he' : (R-2*ε)*dist u.val (e p.2)^2 < (R-2*ε)*(r/2)^2 := by
      rw [he]
      have h₃ : 0 ≤ 1 - ⟪e p.2,u.val⟫ := sub_nonneg.mpr (by
        simpa [norm_e] using real_inner_le_norm (e p.2) u.val)
      linarith [mul_nonneg hx h₃]
    exact mul_lt_mul_of_pos_left
      (lt_of_pow_lt_pow_left₀ 2 (half_pos hr).le (lt_of_mul_lt_mul_left he' h₀.le)) h₀
  exact (add_lt_add hh (mem_ball.mp h₁)).trans_eq (add_halves r)

namespace Chart

variable (C : Chart ε)

theorem slice_properties : ∀ᶠ p in 𝓝 (0 : Param), ∀ z ∈ disk p.1,
    front ε p (C.ψ (p,z)) = z ∧ ‖C.ψ (p,z)‖ = 1 ∧ Good ε p (C.ψ (p,z)) ∧
      Function.Injective (C.D p z) := by
  filter_upwards [disk_near (C.inverse.and C.jac_regular)] with p hp z hz
  have h := hp z hz
  exact ⟨h.1.1,h.1.2.1,h.1.2.2,h.2.2⟩

theorem cap_covers (hε : Small ε) : ∀ᶠ p in 𝓝 (0 : Param), 0 ≤ p.1 →
    ∀ u : Directions 2, deficit ε p.1 p.2 u < p.1 →
      u.val ∈ (fun z => C.ψ (p,z)) '' disk p.1 := by
  filter_upwards [cap_near hε C.reverse] with p hp hx u hu
  obtain ⟨ha,hb⟩ := hp hx u hu (norm_dir u)
  exact ⟨front ε p u.val,(mem_disk hx _).mpr ((front_norm u hb).trans_le hu.le),ha⟩

end Chart

end Orlicz.Counter
