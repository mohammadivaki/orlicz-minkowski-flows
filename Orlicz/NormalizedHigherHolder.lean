/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-PaperLib.
Adapted from PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov.HolderEstimate.
The time argument of the operator is replaced by a differentiable
parameter whose derivative is bounded in absolute value by one.
-/
module

public import PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov.HolderEstimate
import all PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov.HolderEstimate
import PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov.InitialGluing
import Orlicz.NormalizedHigherOscillation

/-! # The interior parabolic Hölder estimate with a variable parameter -/

public section
noncomputable section

namespace TauCeti.PDE

open Filter Function Matrix MeasureTheory Metric Set Topology
open PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov
open scoped ContDiff Matrix.Norms.Elementwise RealInnerProductSpace

variable {n : ℕ}

set_option maxHeartbeats 1400000

/-- The second derivatives have a uniform parabolic Hölder bound away from the
initial time. The bound involves only the Lipschitz constant of the parameter,
normalized here to one. -/
theorem param_positiveTime_holder
    {U K : Set (EuclideanSpace ℝ (Fin n))}
    {Ω_jet K_jet : Set (EuclideanSpace ℝ (Fin n) × ℝ × ℝ × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin n) (Fin n) ℝ)}
    {F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → ℝ}
    {lam₀ Lam₀ M₂ ε : ℝ}
    (hn : 0 < n) (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hΩ : IsOpen Ω_jet)
    (hΩ_conv : ∀ x t z p (R₁ R₂ : Matrix (Fin n) (Fin n) ℝ), R₁.IsSymm → R₂.IsSymm →
      (x, t, z, p, R₁) ∈ Ω_jet → (x, t, z, p, R₂) ∈ Ω_jet →
      ∀ θ ∈ Icc (0 : ℝ) 1, (x, t, z, p, (1 - θ) • R₁ + θ • R₂) ∈ Ω_jet)
    (hK_jet : IsCompact K_jet) (hK_sub : K_jet ⊆ Ω_jet)
    (hF_sm : ContDiffOn ℝ ∞
      (fun q : _ × _ × _ × _ × _ ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) Ω_jet)
    (hF_conc : ∀ x t z p (R₁ R₂ : Matrix (Fin n) (Fin n) ℝ), R₁.IsSymm → R₂.IsSymm →
      (∀ θ ∈ Icc (0 : ℝ) 1, (x, t, z, p, (1 - θ) • R₁ + θ • R₂) ∈ Ω_jet) →
      ∀ θ ∈ Icc (0 : ℝ) 1,
        (1 - θ) * F x t z p R₁ + θ * F x t z p R₂ ≤ F x t z p ((1 - θ) • R₁ + θ • R₂))
    (hlam : 0 < lam₀) (hLam : lam₀ ≤ Lam₀) (hM₂ : 0 ≤ M₂) (hε : 0 < ε) :
    ∃ β C₂ : ℝ, 0 < β ∧ β < 1 ∧ 0 ≤ C₂ ∧ ∀ t₀ T u (c : ℝ → ℝ), t₀ + ε ≤ T →
      (∀ t ∈ Ioc t₀ T, DifferentiableAt ℝ c t ∧ |deriv c t| ≤ 1) →
      (∀ t ∈ Ioc t₀ T, ∀ s ∈ Ioc t₀ T, dist (c t) (c s) ≤ dist t s) →
      (∀ z ∈ U ×ˢ Ioc t₀ T, ContDiffAt ℝ ∞ (uncurry u) z) →
      (∀ x ∈ U, ∀ t ∈ Ioc t₀ T,
        (x, c t, u x t, gradient (fun y ↦ u y t) x, hessianMatrix (fun y ↦ u y t) x) ∈ K_jet) →
      (∀ x ∈ U, ∀ t ∈ Ioc t₀ T, deriv (u x) t =
        F x (c t) (u x t) (gradient (fun y ↦ u y t) x) (hessianMatrix (fun y ↦ u y t) x)) →
      (∀ x ∈ U, ∀ t ∈ Ioc t₀ T, IsUniformlyParabolicMatrix lam₀ Lam₀
        (matrixPartialDeriv (F x (c t) (u x t) (gradient (fun y ↦ u y t) x))
          (hessianMatrix (fun y ↦ u y t) x))) →
      (∀ x ∈ U, ∀ t ∈ Ioc t₀ T, |u x t| + ‖gradient (fun y ↦ u y t) x‖ +
        |deriv (u x) t| + (∑ i, ∑ j, |hessianMatrix (fun y ↦ u y t) x i j|) ≤ M₂) →
      MemParabolicHolderC2Beta β C₂ (K ×ˢ Icc (t₀ + ε) T) u := by
  by_cases hKne : K.Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty.mp hKne]
    refine ⟨1 / 2, 0, by norm_num, by norm_num, le_rfl, fun t₀ T u _ _ _ _ _ _ _ _ _ ↦ ?_⟩
    rw [Set.empty_prod]
    exact memParabolicHolderC2Beta_empty (by norm_num) (by norm_num) le_rfl u
  obtain ⟨d_x, hdx_pos, hdx_sub⟩ := exists_spatial_margin hU hK hKU hKne
  obtain ⟨N, γ, α, r₀, η, C_E, _, hγ_norm, hα, hr₀_pos, hr₀_le1, hη_pos, hη_lt1, hCE_nn, hosc⟩ :=
    param_oscillation_contraction hn hΩ hΩ_conv hK_jet hK_sub hF_sm hF_conc
      hlam hLam hM₂
  let Lam₁ : ℝ := Lam₀ + lam₀ / 2
  have hLam₁_pos : 0 < Lam₁ := by dsimp only [Lam₁]; linarith
  let h₀ : ℝ := parabolicTimeScale n Lam₁
  have hh₀_pos : 0 < h₀ := parabolicTimeScale_pos hn hLam₁_pos
  let θ_s : ℝ := parabolicShrinkFactor n
  have hθs_pos : 0 < θ_s := parabolicShrinkFactor_pos hn
  have hθs_lt1 : θ_s < 1 := parabolicShrinkFactor_lt_one hn
  have hsqn_pos : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  let c_rad : ℝ := min r₀ (min (d_x / (40 * √(n : ℝ))) (√(ε / (128 * h₀))))
  have hc_pos : 0 < c_rad :=
    lt_min hr₀_pos (lt_min (div_pos hdx_pos (by positivity))
      (Real.sqrt_pos.mpr (div_pos hε (by positivity))))
  have hc_r0 : c_rad ≤ r₀ := min_le_left _ _
  have hc_dx : c_rad ≤ d_x / (40 * √(n : ℝ)) := (min_le_right _ _).trans (min_le_left _ _)
  have hc_t : c_rad ≤ √(ε / (128 * h₀)) := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨β, δ, hβ_pos, hβ_lt1, hδ_pos, hδ_le4, hβ_η, hδ_CE⟩ :=
    exists_holder_exp_and_step hθs_pos hθs_lt1 hη_pos hη_lt1 hCE_nn
  let C_abs : ℝ := max ((4 / (θ_s * c_rad)) ^ β * (2 * ((N + 1 : ℕ) : ℝ) * M₂))
    (C_E / (θ_s ^ β * δ ^ 2))
  have hC_abs_nn : 0 ≤ C_abs := le_trans (by positivity) (le_max_right _ _)
  let C_A : ℝ := (4 / (1 - η)) * C_abs
  have hC_A_nn : 0 ≤ C_A := mul_nonneg (div_nonneg (by norm_num) (by linarith)) hC_abs_nn
  let c_cyl : ℝ := max 1 (1 / √(8 * h₀))
  let H_W : ℝ := max (C_A * (2 * c_cyl) ^ β) (2 * M₂ / (c_rad / (2 * c_cyl)) ^ β)
  let C_α : ℝ := (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin N, |α i j k|) + 1
  let H₂ : ℝ := C_α * H_W
  let C₂ : ℝ := max M₂ (max H₂ (max ((1 + (n : ℝ) ^ 2) * H₂)
    (2 * M₂ / ((d_x / 2) ^ 2) ^ ((1 + β) / 2))))
  refine ⟨β, C₂, hβ_pos, hβ_lt1, hM₂.trans (le_max_left _ _),
    fun t₀ T u c hT hc hcl hu_sm hu_jet hu_pde hu_par hu_bd ↦ ?_⟩
  refine memParabolicHolderC2Beta_of_osc_bound hn hLam₁_pos hdx_pos hdx_sub hε hc_pos hc_dx hc_t
    hβ_pos hβ_lt1 hC_A_nn hM₂ hγ_norm hα hu_sm hu_bd fun hσ hz hρ ↦ ?_
  exact sSup_oscillation_bound hn hK hKne hLam₁_pos hdx_pos hdx_sub hε hT hr₀_le1 hc_pos
    hc_r0 hc_dx hc_t hη_pos hη_lt1 hCE_nn hβ_pos hβ_lt1 hδ_pos hδ_le4 hβ_η hδ_CE hγ_norm
    hu_sm hu_bd (fun hr hr_le hh hh_le hE hQ2 hE_mod ↦
      hosc (c := c) hr hr_le hh hh_le hE
        (fun w hw ↦ hc w.2 (hQ2 hw).2)
        (fun w hw z hz ↦ hcl w.2 (hQ2 hw).2 z.2 (hQ2 hz).2)
        (fun w hw ↦ hu_sm w (hQ2 hw))
        (fun w hw ↦ hu_jet w.1 (hQ2 hw).1 w.2 (hQ2 hw).2)
        (fun w hw ↦ hu_pde w.1 (hQ2 hw).1 w.2 (hQ2 hw).2)
        (fun w hw ↦ hu_par w.1 (hQ2 hw).1 w.2 (hQ2 hw).2)
        (fun w hw ↦ hu_bd w.1 (hQ2 hw).1 w.2 (hQ2 hw).2)
        hE_mod)
    hσ hz hρ

end TauCeti.PDE
end
