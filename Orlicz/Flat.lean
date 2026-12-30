import Orlicz.FlatSphere
import Orlicz.FlatScalar

/-! # The hypotheses of Theorem 2.3 do not imply the power gradient inequality

Take f = 1. The energy gap on the sphere of radius 1 + x equals the area of
the unit sphere times exp(−1/x) for 0 < x ≤ 1. The unit sphere is stationary.
The conclusion concerns the gradient inequality used in the length argument.
-/

noncomputable section
open Set Filter Topology MeasureTheory
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace Orlicz
namespace Flat

variable {n : ℕ} {M : Surface n} {x : ℝ}

theorem datum (n : ℕ) : Datum (1 : Profile n) (area n) := by
  refine ⟨fun _ => ⟨fun _ => 1, contDiffAt_const, Eventually.of_forall fun _ => rfl⟩,
    fun _ => zero_lt_one, ?_⟩
  simp

theorem stationary (n : ℕ) : Stationary (1 : Profile n) (speed n) (sphere n) 1 := by
  have hh (u) : (sphere n).h u = 1 := sphere_support u
  intro u
  rw [sigma hh zero_lt_one, hh]
  simp [speed, reciprocal, χ_one (by norm_num : (1 : ℝ) ∈ Icc 1 2), D]

theorem gap (h : ∀ u, M.h u = 1 + x) (hx : 1 + x ∈ Icc (1 : ℝ) 2) :
    Path.energy (area n) (fromOne (speed n)) (sphere n) -
      Path.energy (area n) (fromOne (speed n)) M = (area n).real univ * expNegInvGlue x := by
  rw [energy (M := sphere n) sphere_support zero_lt_one, energy h (zero_lt_one.trans_le hx.1),
    primitive n (by norm_num : (1 : ℝ) ∈ Icc 1 2), primitive n hx]
  simp only [one_pow, sub_self, expNegInvGlue.zero, add_sub_cancel_left]
  ring

theorem gradient (h : ∀ u, M.h u = 1 + x) (hx : 1 + x ∈ Icc (1 : ℝ) 2) :
    Path.norm2 (Path.grad 1 (speed n) M) = Real.sqrt ((area n).real univ) * D x := by
  have he (u) : Path.grad 1 (speed n) M u = -D x := by
    rw [Path.grad, sigma h (zero_lt_one.trans_le hx.1), h]
    change (1 + x) ^ n - 1 / (1 * speed n (1 + x)) = _
    rw [one_mul, inv_speed n hx, add_sub_cancel_left]
    ring
  simp only [Path.norm2, he, neg_sq, integral_const, smul_eq_mul]
  rw [Real.sqrt_mul (mass_pos n).le, Real.sqrt_sq (show 0 ≤ D x from
    mul_nonneg (sq_nonneg _) (expNegInvGlue.nonneg _))]

theorem failure_at_sphere (n : ℕ) :
    ¬Path.GradientAt (area n) 1 (speed n) (fromOne (speed n)) (sphere n) := by
  intro I
  obtain ⟨θ, C, hθ, _, hI⟩ := I
  have hp (i) : 0 < 1 + step i := zero_lt_one.trans_le (radius_mem i).1
  choose Y hY using fun i => round_surface n (hp i)
  have hi := hI Y (smooth_limit hY hp radius_tendsto)
  obtain ⟨i, hi, hs⟩ := (hi.and
    (step_tendsto.eventually (obstruction (mass_pos n) hθ.1 C))).exists
  have hg := gap (hY i) (radius_mem i)
  have he := hi (sub_nonneg.mp (hg.symm ▸
    (mul_pos (mass_pos n) (expNegInvGlue.pos_of_pos (step_pos i))).le))
  rw [hg, gradient (hY i) (radius_mem i)] at he
  exact hs.not_ge he

theorem failure (n : ℕ) :
    ¬Path.GradientInequality (area n) 1 (speed n) (fromOne (speed n)) :=
  fun I => failure_at_sphere n (I (sphere n) (stationary n))

end Flat

/-- Smooth positive data satisfying Theorem 2.3(2) for which the gradient
inequality fails along a sequence of spheres converging to the unit sphere. -/
theorem gradient_obstruction (n : ℕ) :
    ∃ ϕ, Speed ϕ ∧ SeparatedLimits (1 : Profile n) ϕ ∧
      ¬Path.GradientInequality (area n) 1 ϕ (fromOne ϕ) :=
  ⟨Flat.speed n, Flat.smooth n, Flat.separation n, Flat.failure n⟩

end Orlicz
