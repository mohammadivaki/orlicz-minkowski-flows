import Orlicz.Gradient
import Orlicz.EvenPowers

/-! # Smooth convergence of spheres and the energy on spheres -/

noncomputable section
open Set Filter Topology MeasureTheory ConvexBody
open scoped ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace Orlicz.Flat

variable {n : ℕ} {M : Surface n} {r : ℝ}

theorem sigma (h : ∀ u, M.h u = r) (hr : 0 < r) : ∀ u, M.σ u = r ^ n := by
  have hp : Prescribed n M.h M.σ := fun u => ⟨_, M.principal u, M.density u⟩
  have hq : Prescribed n M.h (fun _ => r ^ n) := by
    rw [show ⇑M.h = fun _ => r from funext h]
    exact fun u => ⟨_, principal_constant u hr, by simp [pk_const]⟩
  exact congrFun (hp.density_unique hq)

theorem ball_eq (h : ∀ u, M.h u = r) (hr : 0 < r) : M.K = r • (sphere n).K := by
  apply eq_iff_forall_innerSupportFun_sphere_eq.mpr
  intro u
  rw [innerSupportFun_smul hr.le]
  change M.h u = r * (sphere n).h u
  rw [h u, show (sphere n).h u = 1 from sphere_support u, mul_one]

theorem mass_pos (n : ℕ) : 0 < (area n).real univ := by
  let _ := directions_nonempty n
  exact ENNReal.toReal_pos (isOpen_univ.measure_pos (area n) univ_nonempty).ne' (measure_ne_top _ _)

theorem energy (h : ∀ u, M.h u = r) (hr : 0 < r) (Φ : ℝ → ℝ) :
    Path.energy (area n) Φ M =
      (area n).real univ * (r ^ (n + 1) / ((n : ℝ) + 1) - Φ r) := by
  have hv := support_integral M.K
  rw [M.integrate] at hv
  change (∫ u, M.σ u * M.h u ∂area n) = _ at hv
  simp only [sigma h hr, h, integral_const, smul_eq_mul] at hv
  have hp : (n : ℝ)+1 ≠ 0 := by positivity
  simp only [Path.energy, entropy, h, integral_const, smul_eq_mul, mul_sub, pow_succ]
  rw [← mul_div_assoc, hv, mul_div_cancel_left₀ _ hp]

variable {R : ℕ → ℝ} {Y : ℕ → Surface n}

theorem ball_limit (h : ∀ i u, (Y i).h u = R i) (hp : ∀ i, 0 < R i)
    (ht : Tendsto R atTop (𝓝 1)) :
    Tendsto (fun i => (Y i).K) atTop (𝓝 (sphere n).K) := by
  simp_rw [fun i => ball_eq (h i) (hp i)]
  simpa only [one_smul] using ht.smul (tendsto_const_nhds (x := (sphere n).K))

theorem sigma_limit (h : ∀ i u, (Y i).h u = R i) (hp : ∀ i, 0 < R i)
    (ht : Tendsto R atTop (𝓝 1)) :
    Tendsto (fun i => (Y i).σ) atTop (𝓝 (sphere n).σ) := by
  have h₀ : (sphere n).σ = ContinuousMap.const _ ((1 : ℝ) ^ n) :=
    ContinuousMap.ext (sigma (M := sphere n) sphere_support zero_lt_one)
  have he (i) : (Y i).σ = ContinuousMap.const _ (R i ^ n) :=
    ContinuousMap.ext (sigma (h i) (hp i))
  simp_rw [h₀, he]
  have hc : Continuous (fun x : ℝ => (ContinuousMap.const (Directions n) x : Profile n)) :=
    ContinuousMap.continuous_of_continuous_uncurry _ continuous_fst
  exact hc.continuousAt.tendsto.comp (ht.pow n)

theorem smooth_limit (h : ∀ i u, (Y i).h u = R i) (hp : ∀ i, 0 < R i)
    (ht : Tendsto R atTop (𝓝 1)) : SmoothLimit atTop Y (sphere n) := by
  intro k
  let g := (sphere n).K.innerSupportFun
  have he (i) : (Y i).K.innerSupportFun = R i • g := by
    rw [ball_eq (h i) (hp i)]
    funext x
    exact innerSupportFun_smul (hp i).le _ _
  have hs : ∀ x ∈ Metric.sphere (0 : Ambient n) 1, ContDiffAt ℝ k g x := by
    intro x hx
    have hh : x ≠ 0 := by
      intro hx₀
      simp [hx₀] at hx
    exact ((sphere n).smooth.contDiffAt (isOpen_compl_singleton.mem_nhds hh)).of_le (by simp)
  have hc : ContinuousOn (iteratedFDeriv ℝ k g) (Metric.sphere 0 1) :=
    fun x hx => ((hs x hx).continuousAt_iteratedFDeriv le_rfl).continuousWithinAt
  obtain ⟨B,hB⟩ := (isCompact_sphere _ _).bddAbove_image hc.norm
  have hh : Tendsto (fun i => ‖1 - R i‖ * B) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub ht).norm.mul_const B
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hh.eventually (gt_mem_nhds hε)] with i hi x hx
  change dist (iteratedFDeriv ℝ k g x) (iteratedFDeriv ℝ k (Y i).K.innerSupportFun x) < ε
  rw [he i, iteratedFDeriv_const_smul_apply (hs x hx), dist_eq_norm,
    ← show (1 - R i) • iteratedFDeriv ℝ k g x =
      iteratedFDeriv ℝ k g x - R i • iteratedFDeriv ℝ k g x by rw [sub_smul, one_smul], norm_smul]
  exact (mul_le_mul_of_nonneg_left (hB ⟨x, hx, rfl⟩) (norm_nonneg _)).trans_lt hi

end Orlicz.Flat
