import Orlicz.FlatSpeed

/-! # The obstruction to a power gradient inequality in one variable -/

noncomputable section
open Set Filter Topology
namespace Orlicz.Flat

/-- The factor exp(θ/x) dominates x⁻² for every θ > 0. -/
theorem obstruction {A θ : ℝ} (hA : 0 < A) (hθ : 0 < θ) (C : ℝ) :
    ∀ᶠ x in 𝓝[>] (0 : ℝ), C * (Real.sqrt A * D x) < (A * expNegInvGlue x) ^ (1 - θ) := by
  have hh := (tendsto_exp_mul_div_rpow_atTop 2 θ hθ).comp tendsto_inv_nhdsGT_zero
  have hp := Real.rpow_pos_of_pos hA (1 - θ)
  filter_upwards [hh.eventually (eventually_gt_atTop (C * Real.sqrt A / A ^ (1 - θ))),
    self_mem_nhdsWithin] with x hx hx'
  have hu : 0 < x := hx'
  change C * Real.sqrt A / A ^ (1 - θ) < Real.exp (θ * x⁻¹) / (x⁻¹) ^ (2 : ℝ) at hx
  rw [Real.rpow_two] at hx
  have hl := (div_lt_div_iff₀ hp (sq_pos_of_pos (inv_pos.mpr hu))).mp hx
  have he : expNegInvGlue x = Real.exp (-x⁻¹) := by simp [expNegInvGlue, hu.not_ge]
  have hw : (Real.exp (-x⁻¹)) ^ (1 - θ) =
      Real.exp (θ * x⁻¹) * Real.exp (-x⁻¹) := by
    rw [← Real.exp_mul, ← Real.exp_add]
    congr 1
    ring
  rw [D, he, Real.mul_rpow hA.le (Real.exp_pos _).le, hw]
  convert mul_lt_mul_of_pos_right hl (Real.exp_pos (-x⁻¹)) using 1 <;> ring

def step (i : ℕ) := ((i : ℝ) + 1)⁻¹

theorem step_pos (i : ℕ) : 0 < step i := by unfold step; positivity

theorem step_tendsto : Tendsto step atTop (𝓝[>] (0 : ℝ)) := by
  have ht : Tendsto (fun i : ℕ => (i : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  exact tendsto_nhdsWithin_iff.mpr ⟨ht.inv_tendsto_atTop, Eventually.of_forall step_pos⟩

theorem radius_mem (i : ℕ) : 1 + step i ∈ Icc (1 : ℝ) 2 := by
  have h : step i ≤ 1 := inv_le_one_of_one_le₀ (by simp)
  exact ⟨le_add_of_nonneg_right (step_pos i).le, by linarith⟩

theorem radius_tendsto : Tendsto (fun i => 1 + step i) atTop (𝓝 1) := by
  simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add
    (tendsto_nhdsWithin_iff.mp step_tendsto).1

end Orlicz.Flat
