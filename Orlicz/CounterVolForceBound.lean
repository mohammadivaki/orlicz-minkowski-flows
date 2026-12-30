import Orlicz.CounterVolForceMoment
import Orlicz.CounterVolForceDerivative

/-! # The quadratic error in each translation moment -/

noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff NNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical ChristoffelMinkowski.Short
open TauCeti TauCeti.ParabolicSpaceTime
open ParabolicCurvature ParabolicCurvature.Analysis ParabolicCurvature.Evolution

namespace Orlicz.Counter

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000

attribute [local instance] derivativesGroup derivativesSpace bilinearGroup bilinearSpace
  dualGroup dualSpace derivativesFinite

namespace Time

variable {α : ℝ≥0} {T ε : ℝ} {p : ℝ × ℝ} {b : Space 2 α} {w : Ambient 2 → ℝ}

variable {F : ℝ → Pair} {s d x y : ℝ}

namespace Force


def src (ε : ℝ) (p : ℝ × ℝ) (F : ℝ → Pair) (u : Directions 2) :=
  Hp ε p.1 p.2 u * (Counter.speed F (Hp ε p.1 p.2 u) - 1)

theorem src_cont (hF : Perturbation F) (hp : Chart.Good ε p) :
    Continuous (src ε p F) := by
  let h := Hp ε p.1 p.2
  have hc : Continuous (Counter.speed F ∘ h) :=
    (speed_smooth hF).smooth.continuousOn.comp_continuous h.continuous hp.hp
  exact h.continuous.mul (hc.sub continuous_const)

theorem scalar_error (hF : Perturbation F) (hs : Scale F x d) (hx : x < R)
    (hu : s ∈ band x) :
    |Counter.speed F s - 1 + deriv (J F) s| ≤ 2 * d^2 := by
  have he : Counter.speed F s - 1 + deriv (J F) s =
      Counter.speed F s * (deriv (J F) s)^2 := by
    have hn : 1 + deriv (J F) s ≠ 0 := by linarith [denominator hF s]
    rw [speed_eq _ (Ioo_subset_Icc_self (band_inside hx hu))]
    field_simp
    ring
  rw [he,abs_mul,abs_pow]
  exact mul_le_mul (speed_bound hF (band_inside hx hu))
    (pow_le_pow_left₀ (abs_nonneg _) (hs.first _ hu) 2) (sq_nonneg _) (by norm_num)

def factor (ε M : ℝ) := ‖g ε‖ * M * 2 * (area 2).real univ

theorem error (hε : Small ε) (hp : Chart.Good ε p) (hx : p.1 ∈ Ico 0 R)
    (hF : Perturbation F) (hs : Scale F p.1 d) (i : Fin 2) {M : ℝ}
    (hi : ‖basis p i‖ ≤ M) :
    |proj ε p (src ε p F) i + grad ε F p i| ≤ factor ε M * d^2 := by
  have hm := (norm_nonneg _).trans hi
  have hb : Continuous (fun u : Directions 2 => ⟪basis p i,u.val⟫) :=
    continuous_const.inner continuous_subtypeVal
  have hc : Continuous (fun u => weight ε p u * ⟪basis p i,u.val⟫ * src ε p F u) :=
    ((Counter.weight_cont hp.hp).mul hb).mul (src_cont hF hp)
  have hc' : Continuous (fun u => g ε u * ⟪basis p i,u.val⟫ * deriv (J F) (Hp ε p.1 p.2 u)) :=
    ((g ε).continuous.mul hb).mul
    ((contDiff_infty_iff_deriv.mp (J_smooth hF.smooth)).2.continuous.comp
      (Hp ε p.1 p.2).continuous)
  unfold proj grad
  rw [← integral_add (integrable_cont _ hc) (integrable_cont _ hc'),← Real.norm_eq_abs]
  have he (u : Directions 2) : weight ε p u * ⟪basis p i,u.val⟫ * src ε p F u +
      g ε u * ⟪basis p i,u.val⟫ * deriv (J F) (Hp ε p.1 p.2 u) =
      g ε u * ⟪basis p i,u.val⟫ *
        (Counter.speed F (Hp ε p.1 p.2 u) - 1 + deriv (J F) (Hp ε p.1 p.2 u)) := by
    unfold src weight
    have := (hp.hp u).ne'
    field_simp
  simp_rw [he]
  refine le_trans (norm_integral_le_of_norm_le_const
    (C:=‖g ε‖ * M * (2*d^2)) (ae_of_all _ fun u => ?_)) ?_
  · rw [norm_mul,norm_mul,Real.norm_eq_abs (Counter.speed F _ - 1 + _)]
    refine mul_le_mul (mul_le_mul ((g ε).norm_coe_le_norm u) ?_ (norm_nonneg _) (norm_nonneg _))
      (scalar_error hF hs hx.2 (Hp_bounds hε hx.1 p.2 u)) (abs_nonneg _) (by positivity)
    simpa [norm_dir] using (norm_inner_le_norm (𝕜:=ℝ) (basis p i) u.val).trans
      (mul_le_mul_of_nonneg_right hi (norm_nonneg _))
  · unfold factor
    exact le_of_eq (by ring)

theorem near (hε : Small ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ p in 𝓝 (0:ℝ × ℝ), Chart.Good ε p ∧
      (∀ i, ‖basis p i‖ ≤ M) ∧ (∀ i j, |(Gram ε p)⁻¹ i j| ≤ M) := by
  have h := (Gram_regular hε).self_of_nhds
  have hb : ∀ᶠ M : ℝ in atTop, ∀ i, ∀ᶠ p in 𝓝 (0:ℝ × ℝ), ‖basis p i‖ ≤ M := by
    refine eventually_all.mpr fun i => ?_
    filter_upwards [eventually_gt_atTop ‖basis 0 i‖] with M hM
    exact ((basis_smooth i).continuous.norm.tendsto 0).eventually (ge_mem_nhds hM)
  have hi : ∀ᶠ M : ℝ in atTop, ∀ i j, ∀ᶠ p in 𝓝 (0:ℝ × ℝ),
      |(Gram ε p)⁻¹ i j| ≤ M := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    filter_upwards [eventually_gt_atTop |(Gram ε 0)⁻¹ i j|] with M hM
    exact (h.inverse i j).continuousAt.abs.eventually (ge_mem_nhds hM)
  obtain ⟨M,hM,hb,hi⟩ := ((eventually_gt_atTop (0:ℝ)).and (hb.and hi)).exists
  exact ⟨M,hM,(Chart.good_origin hε).near_p.and ((eventually_all.mpr hb).and
    (eventually_all.mpr fun i => eventually_all.mpr (hi i)))⟩

end Force
end Time

end Orlicz.Counter
