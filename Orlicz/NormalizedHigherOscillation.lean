/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-PaperLib.
Adapted from PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov.HolderOscillation.
The time argument of the operator is replaced by a differentiable
parameter whose derivative is bounded in absolute value by one.
-/
module

public import PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov.HolderOscillation
import all PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov.HolderOscillation
import PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov.InitialGluing
import Orlicz.NormalizedHigherJet

/-! # Evans–Krylov oscillation contraction for Lipschitz parameters -/

public section
noncomputable section

namespace TauCeti.PDE

open Filter Function Matrix MeasureTheory Metric Set Topology
open PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov
open scoped ContDiff Matrix.Norms.Elementwise RealInnerProductSpace

variable {n : ℕ}

set_option maxHeartbeats 1400000

/-- The parameter varies among all differentiable contractions of the time interval.
The oscillation estimate is uniform over this family. -/
theorem param_oscillation_contraction
    {Ω_jet K_jet : Set (EuclideanSpace ℝ (Fin n) × ℝ × ℝ × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin n) (Fin n) ℝ)}
    {F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → ℝ}
    {lam₀ Lam₀ M₂ : ℝ}
    (hn : 0 < n) (hΩ : IsOpen Ω_jet)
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
    (hlam : 0 < lam₀) (hLam : lam₀ ≤ Lam₀) (hM₂ : 0 ≤ M₂) :
    ∃ (N : ℕ) (γ : Fin N → EuclideanSpace ℝ (Fin n)) (α : Fin n → Fin n → Fin N → ℝ)
      (r₀ η C_E : ℝ),
      0 < N ∧ (∀ k, ‖γ k‖ = 1) ∧
      (∀ i j (H : Matrix (Fin n) (Fin n) ℝ), H.IsSymm →
        H i j = ∑ k, α i j k * quadForm H (γ k)) ∧
      0 < r₀ ∧ r₀ ≤ 1 ∧ 0 < η ∧ η < 1 ∧ 0 ≤ C_E ∧
      ∀ {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {x_c : EuclideanSpace ℝ (Fin n)}
        {t_c r h E : ℝ} {c : ℝ → ℝ},
        0 < r → r ≤ r₀ → 0 < h → h ≤ r → 0 ≤ E →
        (∀ z ∈ parabolicCylinder n (Lam₀ + lam₀ / 2) x_c t_c (2 * r),
          DifferentiableAt ℝ c z.2 ∧ |deriv c z.2| ≤ 1) →
        (∀ z ∈ parabolicCylinder n (Lam₀ + lam₀ / 2) x_c t_c (2 * r),
          ∀ w ∈ parabolicCylinder n (Lam₀ + lam₀ / 2) x_c t_c (2 * r),
            dist (c z.2) (c w.2) ≤ dist z.2 w.2) →
        (∀ z ∈ parabolicCylinder n (Lam₀ + lam₀ / 2) x_c t_c (2 * r),
          ContDiffAt ℝ ∞ (uncurry u) z) →
        (∀ z ∈ parabolicCylinder n (Lam₀ + lam₀ / 2) x_c t_c (2 * r),
          (z.1, c z.2, u z.1 z.2, gradient (fun y ↦ u y z.2) z.1,
            hessianMatrix (fun y ↦ u y z.2) z.1) ∈ K_jet) →
        (∀ z ∈ parabolicCylinder n (Lam₀ + lam₀ / 2) x_c t_c (2 * r),
          deriv (u z.1) z.2 =
            F z.1 (c z.2) (u z.1 z.2) (gradient (fun y ↦ u y z.2) z.1)
              (hessianMatrix (fun y ↦ u y z.2) z.1)) →
        (∀ z ∈ parabolicCylinder n (Lam₀ + lam₀ / 2) x_c t_c (2 * r),
          IsUniformlyParabolicMatrix lam₀ Lam₀
            (matrixPartialDeriv (F z.1 (c z.2) (u z.1 z.2) (gradient (fun y ↦ u y z.2) z.1))
              (hessianMatrix (fun y ↦ u y z.2) z.1))) →
        (∀ z ∈ parabolicCylinder n (Lam₀ + lam₀ / 2) x_c t_c (2 * r),
          |u z.1 z.2| + ‖gradient (fun y ↦ u y z.2) z.1‖ + |deriv (u z.1) z.2| +
            (∑ i, ∑ j, |hessianMatrix (fun y ↦ u y z.2) z.1 i j|) ≤ M₂) →
        (∀ (k : Fin N) (z : EuclideanSpace ℝ (Fin n) × ℝ) (s : ℝ),
          z ∈ parabolicCylinder n (Lam₀ + lam₀ / 2) x_c t_c r → |s| ≤ h →
          |evansKrylovFuncs γ u k.succ (z.1 + s • γ k, z.2) -
            evansKrylovFuncs γ u k.succ z| ≤ E) →
        (∑ j : Fin (N + 1),
          parabolicOscillation (evansKrylovFuncs γ u j)
            (parabolicCylinder n (Lam₀ + lam₀ / 2) x_c t_c (parabolicShrinkFactor n * r))) ≤
          η * (∑ j : Fin (N + 1),
            parabolicOscillation (evansKrylovFuncs γ u j)
              (parabolicCylinder n (Lam₀ + lam₀ / 2) x_c t_c (2 * r))) +
          C_E * (E + r ^ 3 / h ^ 2) := by
  let lam₁ : ℝ := lam₀ / 2
  let Lam₁ : ℝ := Lam₀ + lam₀ / 2
  have hlam₁ : 0 < lam₁ := half_pos hlam
  have hLam₁_le : lam₁ ≤ Lam₁ := by dsimp only [lam₁, Lam₁]; linarith
  have hLam₁ : 0 < Lam₁ := hlam₁.trans_le hLam₁_le
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsqn_ge1 : (1 : ℝ) ≤ √(n : ℝ) := Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr hn)
  have hsqn_pos : (0 : ℝ) < √(n : ℝ) := by linarith
  obtain ⟨N, γ, δ₁, δ₂, hN_pos, hδ₁_pos, hδ₁₂, hγ_norm, hdecomp, hrecon⟩ :=
    exists_rankOne_cone_decomposition (n := n) hn hlam₁ hLam₁_le
  choose α hα using hrecon
  obtain ⟨p₀, C_wh, hp₀_pos, hp₀_half, hC_wh_pos, hwh⟩ :=
    parabolic_weak_harnack (n := n) hn hlam₁ hLam₁_le
  have hp₀_le1 : p₀ ≤ 1 := hp₀_half.trans (by norm_num)
  let K_p : Set (Jet5 n) := parabolicJetSubset K_jet F lam₀ Lam₀
  have hKp_cpt : IsCompact K_p := isCompact_parabolicJetSubset hΩ hK_jet hK_sub hF_sm
  have hKp_sub : K_p ⊆ Ω_jet := (parabolicJetSubset_subset K_jet F lam₀ Lam₀).trans hK_sub
  obtain ⟨ρ_jet, L_F, L_DF, hρ_pos, hLF_nn, hLDF_nn, hthick⟩ :=
    exists_jet_thickening_constants hΩ hKp_cpt hKp_sub hF_sm
  let C_jet : ℝ := (20 * √(n : ℝ) + 64 * (n : ℝ)) +
    M₂ * (20 * √(n : ℝ) + 64 * (n : ℝ)) + 52 * M₂ * √(n : ℝ)
  have hC_jet_pos : 0 < C_jet := by dsimp only [C_jet]; positivity
  let C_F : ℝ := L_F * C_jet
  have hC_F_nn : 0 ≤ C_F := mul_nonneg hLF_nn hC_jet_pos.le
  let r₀ : ℝ := min 1 (min (ρ_jet / C_jet)
    (min (lam₀ / (2 * (n : ℝ) ^ 2 * (L_DF * C_jet + 1)))
      (parabolicMaxDrift lam₁ / (8 * √(n : ℝ) * (L_F + 1)))))
  have hr₀_pos : 0 < r₀ := by
    have hmd := parabolicMaxDrift_pos hlam₁
    dsimp only [r₀]
    exact lt_min zero_lt_one (lt_min (div_pos hρ_pos hC_jet_pos)
      (lt_min (div_pos hlam (by positivity)) (div_pos hmd (by positivity))))
  have hr₀_le1 : r₀ ≤ 1 := min_le_left _ _
  let δ₁' : ℝ := min 1 δ₁
  let δ₂' : ℝ := max 1 δ₂
  have hδ₁'_pos : 0 < δ₁' := lt_min zero_lt_one hδ₁_pos
  have hδ₁'₂' : δ₁' ≤ δ₂' := (min_le_left _ _).trans (le_max_left _ _)
  let C₃ : ℝ := (2 : ℝ) ^ p₀⁻¹ * (δ₂' / δ₁') * ((N + 1 : ℕ) : ℝ) ^ p₀⁻¹ * C_wh
  have hC₃_pos : 0 < C₃ := by dsimp only [C₃]; positivity
  let C₄ : ℝ := (2 : ℝ) ^ p₀⁻¹ * (δ₂' / δ₁' * (N : ℝ) + 2 * C_F / δ₁') +
    C₃ * ((N : ℝ) + L_F * (1 + M₂) + (N : ℝ) * (4 * C_F))
  have hC₄_nn : 0 ≤ C₄ := by dsimp only [C₄]; positivity
  let K₁ : ℝ := max 2 (((N + 1 : ℕ) : ℝ) * C₃)
  have hK₁_ge2 : 2 ≤ K₁ := le_max_left _ _
  have hK₁_pos : 0 < K₁ := by linarith
  let η : ℝ := (K₁ - 1) / K₁
  have hη_pos : 0 < η := div_pos (by linarith) hK₁_pos
  have hη_lt1 : η < 1 := (div_lt_one hK₁_pos).mpr (by linarith)
  let C_E : ℝ := (((N + 1 : ℕ) : ℝ) * C₄) / K₁
  have hC_E_nn : 0 ≤ C_E := by dsimp only [C_E]; positivity
  refine ⟨N, γ, α, r₀, η, C_E, hN_pos, hγ_norm, hα, hr₀_pos, hr₀_le1, hη_pos, hη_lt1, hC_E_nn, ?_⟩
  intro u x_c t_c r h E c hr hr_le hh hh_le hE hc hcl hu_sm hu_jet hu_pde hu_par hu_bd hE_mod
  have hr_le1 : r ≤ 1 := hr_le.trans hr₀_le1
  have hh₀_pos : 0 < parabolicTimeScale n Lam₁ := parabolicTimeScale_pos hn hLam₁
  let Q2 := parabolicCylinder n Lam₁ x_c t_c (2 * r)
  let Q1 := parabolicCylinder n Lam₁ x_c t_c r
  let Qbot := parabolicBottomCylinder n Lam₁ x_c t_c r
  let Qtop := parabolicTopCylinder n Lam₁ x_c t_c r
  let Qs := parabolicCylinder n Lam₁ x_c t_c (parabolicShrinkFactor n * r)
  have hQ1_sub_Q2 : Q1 ⊆ Q2 := by
    rintro ⟨x, t⟩ hxt
    dsimp only [Q1, Q2] at hxt ⊢; rw [parabolicCylinder_eq] at hxt ⊢
    rcases hxt with ⟨hx, ht⟩
    refine ⟨?_, ?_, ht.2⟩
    · rw [mem_closedBall] at hx ⊢
      have h1 : 10 * √(n : ℝ) * r ≤ 10 * √(n : ℝ) * (2 * r) := by
        have hpos : 0 ≤ 10 * √(n : ℝ) * r := by positivity
        linarith
      exact hx.trans h1
    · have h2 : 8 * parabolicTimeScale n Lam₁ * r ^ 2 ≤
          8 * parabolicTimeScale n Lam₁ * (2 * r) ^ 2 := by
        have hpos : 0 ≤ 8 * parabolicTimeScale n Lam₁ * r ^ 2 := by positivity
        linarith
      linarith [ht.1]
  have hQbot_sub_Q1 : Qbot ⊆ Q1 := parabolicBottomCylinder_subset hn hLam₁ x_c hr
  have hQtop_sub_Q1 : Qtop ⊆ Q1 := parabolicTopCylinder_subset hn hLam₁ x_c hr
  have hQs_sub_Qtop : Qs ⊆ Qtop := parabolicCylinder_shrink_subset_top hn hLam₁ x_c hr
  have hQs_sub_Q2 : Qs ⊆ Q2 := hQs_sub_Qtop.trans (hQtop_sub_Q1.trans hQ1_sub_Q2)
  have hxc_Qs : (x_c, t_c) ∈ Qs := by
    dsimp only [Qs]; rw [parabolicCylinder_eq]
    have hθ := parabolicShrinkFactor_pos hn
    have hnn : 0 ≤ 8 * parabolicTimeScale n Lam₁ * (parabolicShrinkFactor n * r) ^ 2 := by
      positivity
    exact ⟨mem_closedBall_self (by positivity), by linarith, le_rfl⟩
  have hcomp_bd : ∀ z ∈ Q2, |u z.1 z.2| ≤ M₂ ∧ ‖gradient (fun y ↦ u y z.2) z.1‖ ≤ M₂ ∧
      |deriv (u z.1) z.2| ≤ M₂ ∧
      (∑ i : Fin n, ∑ j : Fin n, |hessianMatrix (fun y ↦ u y z.2) z.1 i j|) ≤ M₂ := by
    intro z hz
    have hb := hu_bd z hz
    have h1 : 0 ≤ |u z.1 z.2| := abs_nonneg _
    have h2 : 0 ≤ ‖gradient (fun y ↦ u y z.2) z.1‖ := norm_nonneg _
    have h3 : 0 ≤ |deriv (u z.1) z.2| := abs_nonneg _
    have h4 : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, |hessianMatrix (fun y ↦ u y z.2) z.1 i j| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hjet_Kp : ∀ z ∈ Q2,
      (z.1, c z.2, u z.1 z.2, gradient (fun y ↦ u y z.2) z.1,
        hessianMatrix (fun y ↦ u y z.2) z.1) ∈ K_p := fun z hz ↦
    mem_parabolicJetSubset.mpr ⟨hu_jet z hz,
      hessianMatrix_isSymm (((hu_sm z hz).comp z.1 (contDiffAt_id.prodMk contDiffAt_const)).of_le
        (natCast_le_infty_ho 2)), hu_par z hz⟩
  have hdist_Q2 : ∀ z ∈ Q2,
      dist (x_c, c t_c, u x_c t_c, gradient (fun y ↦ u y t_c) x_c,
        hessianMatrix (fun y ↦ u y z.2) z.1)
        (z.1, c z.2, u z.1 z.2, gradient (fun y ↦ u y z.2) z.1,
          hessianMatrix (fun y ↦ u y z.2) z.1) ≤ C_jet * r :=
    fun z hz => by
      refine le_trans ?_ (frozen_jet_dist_le hn hLam₁ hM₂ hr hr_le1 hu_sm hcomp_bd z hz)
      simp only [Prod.dist_eq]
      exact max_le_max le_rfl (max_le_max
        (hcl (x_c,t_c) (hQs_sub_Q2 hxc_Qs) z hz) le_rfl)
  let F₀ : Mat n → ℝ := F x_c (c t_c) (u x_c t_c) (gradient (fun y ↦ u y t_c) x_c)
  let A₀ : Euc n → ℝ → Mat n := fun x t ↦
    symPart (matrixPartialDeriv F₀ (hessianMatrix (fun y ↦ u y t) x))
  have hCjet_r : C_jet * r ≤ ρ_jet := by
    have h1 := (le_div_iff₀ hC_jet_pos).mp
      (hr_le.trans ((min_le_right _ _).trans (min_le_left _ _)))
    linarith
  have hF0_prop : ∀ z ∈ Q2,
      (x_c, c t_c, u x_c t_c, gradient (fun y ↦ u y t_c) x_c,
        hessianMatrix (fun y ↦ u y z.2) z.1) ∈ Ω_jet ∧
      |F₀ (hessianMatrix (fun y ↦ u y z.2) z.1) - deriv (u z.1) z.2| ≤ C_F * r ∧
      IsUniformlyParabolicMatrix lam₁ Lam₁ (A₀ z.1 z.2) := by
    intro z hz
    have hq_th := (hthick _ (hjet_Kp z hz)).1
      (x_c, c t_c, u x_c t_c, gradient (fun y ↦ u y t_c) x_c, hessianMatrix (fun y ↦ u y z.2) z.1)
      ((hdist_Q2 z hz).trans hCjet_r)
    refine ⟨hq_th.1, ?_, ?_⟩
    · rw [hu_pde z hz]
      exact hq_th.2.1.trans (by
        calc L_F * dist _ _ ≤ L_F * (C_jet * r) := mul_le_mul_of_nonneg_left (hdist_Q2 z hz) hLF_nn
          _ = C_F * r := by dsimp only [C_F]; ring)
    · refine isUniformlyParabolic_symPart_of_close hn (hu_par z hz) ?_
      have hr2 : r ≤ lam₀ / (2 * (n : ℝ) ^ 2 * (L_DF * C_jet + 1)) :=
        hr_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      have hden_pos : 0 < 2 * (n : ℝ) ^ 2 * (L_DF * C_jet + 1) := by positivity
      have hmul := (le_div_iff₀ hden_pos).mp hr2
      calc ‖matrixPartialDeriv F₀ (hessianMatrix (fun y ↦ u y z.2) z.1) -
              matrixPartialDeriv (F z.1 (c z.2) (u z.1 z.2) (gradient (fun y ↦ u y z.2) z.1))
                (hessianMatrix (fun y ↦ u y z.2) z.1)‖
          ≤ L_DF * dist _ _ := hq_th.2.2
        _ ≤ L_DF * (C_jet * r) := mul_le_mul_of_nonneg_left (hdist_Q2 z hz) hLDF_nn
        _ ≤ (L_DF * C_jet + 1) * r := by linarith
        _ ≤ lam₀ / (2 * (n : ℝ) ^ 2) := by
            rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (n : ℝ) ^ 2)]
            have heq : (L_DF * C_jet + 1) * r * (2 * (n : ℝ) ^ 2) =
                r * (2 * (n : ℝ) ^ 2 * (L_DF * C_jet + 1)) := by ring
            linarith
  let W := evansKrylovFuncs γ u
  have hW_cont : ∀ j : Fin (N + 1), ContinuousOn (W j) Q2 := by
    intro j; refine Fin.cases ?_ (fun k ↦ ?_) j
    · intro z hz
      exact (contDiffAt_deriv_slice (hu_sm z hz)).continuousAt.neg.continuousWithinAt
    · intro z hz
      have hjt := (contDiffAt_jetTuple (hu_sm z hz)).continuousAt
      have hH : ContinuousAt (fun w : Euc n × ℝ ↦ hessianMatrix (fun y ↦ u y w.2) w.1) z :=
        hjt.snd.snd.snd.snd
      have hqf : Continuous (fun M : Mat n ↦ quadForm M (γ k)) := by
        have hq_eq : (fun M : Mat n ↦ quadForm M (γ k)) =
            fun M ↦ ∑ a : Fin n, ∑ b : Fin n, M a b * γ k a * γ k b := by
          funext M; exact quadForm_eq M (γ k)
        rw [hq_eq]
        exact continuous_finset_sum_ho _ _ fun a _ ↦ continuous_finset_sum_ho _ _ fun b _ ↦
          ((((continuous_apply b).comp (continuous_apply a) : Continuous fun M : Mat n ↦ M a b).mul
            continuous_const).mul continuous_const)
      exact (hqf.continuousAt.comp hH).continuousWithinAt
  have hQ2_cpt : IsCompact Q2 := by
    dsimp only [Q2]; rw [parabolicCylinder_eq]; exact (isCompact_closedBall _ _).prod isCompact_Icc
  have hQs_cpt : IsCompact Qs := by
    dsimp only [Qs]; rw [parabolicCylinder_eq]; exact (isCompact_closedBall _ _).prod isCompact_Icc
  let M : Fin (N + 1) → ℝ := fun j ↦ sSup (W j '' Q2)
  let m : Fin (N + 1) → ℝ := fun j ↦ sInf (W j '' Q2)
  let M' : Fin (N + 1) → ℝ := fun j ↦ sSup (W j '' Qs)
  let m' : Fin (N + 1) → ℝ := fun j ↦ sInf (W j '' Qs)
  have hbdd_Q2 : ∀ j, BddAbove (W j '' Q2) ∧ BddBelow (W j '' Q2) := fun j ↦
    ⟨(hQ2_cpt.image_of_continuousOn (hW_cont j)).bddAbove,
      (hQ2_cpt.image_of_continuousOn (hW_cont j)).bddBelow⟩
  have hW_le_M : ∀ j, ∀ z ∈ Q2, W j z ≤ M j := fun j z hz ↦
    le_csSup (hbdd_Q2 j).1 (mem_image_of_mem (W j) hz)
  have hm_le_W : ∀ j, ∀ z ∈ Q2, m j ≤ W j z := fun j z hz ↦
    csInf_le (hbdd_Q2 j).2 (mem_image_of_mem (W j) hz)
  have hQs_ne : Qs.Nonempty := ⟨(x_c, t_c), hxc_Qs⟩
  have hex_max : ∀ j, ∃ z ∈ Qs, W j z = M' j := fun j ↦ by
    obtain ⟨z, hz, hmax⟩ := hQs_cpt.exists_isMaxOn hQs_ne ((hW_cont j).mono hQs_sub_Q2)
    have hbdd_Qs : BddAbove (W j '' Qs) :=
      (hQs_cpt.image_of_continuousOn ((hW_cont j).mono hQs_sub_Q2)).bddAbove
    refine ⟨z, hz, le_antisymm (le_csSup hbdd_Qs (mem_image_of_mem _ hz))
      (csSup_le (hQs_ne.image _) ?_)⟩
    rintro _ ⟨w, hw, rfl⟩; exact hmax hw
  have hex_min : ∀ j, ∃ z ∈ Qs, W j z = m' j := fun j ↦ by
    obtain ⟨z, hz, hmin⟩ := hQs_cpt.exists_isMinOn hQs_ne ((hW_cont j).mono hQs_sub_Q2)
    have hbdd_Qs : BddBelow (W j '' Qs) :=
      (hQs_cpt.image_of_continuousOn ((hW_cont j).mono hQs_sub_Q2)).bddBelow
    refine ⟨z, hz, le_antisymm (le_csInf (hQs_ne.image _) ?_)
      (csInf_le hbdd_Qs (mem_image_of_mem _ hz))⟩
    rintro _ ⟨w, hw, rfl⟩; exact hmin hw
  choose z_max hz_max_mem hz_max_eq using hex_max
  choose z_min hz_min_mem hz_min_eq using hex_min
  let v₀ : Euc n → ℝ → ℝ := fun y s ↦ M 0 + deriv (u y) s
  let w_diff : Fin N → Euc n → ℝ → ℝ := fun k y s ↦
    (u (y + h • γ k) s + u (y - h • γ k) s - 2 * u y s) / h ^ 2
  let v_k : Fin N → Euc n → ℝ → ℝ := fun k y s ↦ M k.succ - w_diff k y s
  let g : Fin (N + 1) → Euc n → ℝ → ℝ := Fin.cons v₀ v_k
  have hshift_Q2 : ∀ (k : Fin N) (z : Euc n × ℝ) (s : ℝ),
      z ∈ Q1 → |s| ≤ h → (z.1 + s • γ k, z.2) ∈ Q2 := by
    rintro k ⟨x, t⟩ s hxt hs
    dsimp only [Q1, Q2] at hxt ⊢; rw [parabolicCylinder_eq] at hxt ⊢
    rcases hxt with ⟨hx, ht⟩
    refine ⟨?_, ?_, ht.2⟩
    · rw [mem_closedBall, dist_eq_norm] at hx ⊢
      have hrew : (x + s • γ k) - x_c = (x - x_c) + s • γ k := by abel
      rw [hrew]
      have htri := norm_add_le (x - x_c) (s • γ k)
      rw [norm_smul, Real.norm_eq_abs, hγ_norm k, mul_one] at htri
      have h10 : 10 * √(n : ℝ) * r + h ≤ 10 * √(n : ℝ) * (2 * r) := by
        have h1r : r ≤ 10 * √(n : ℝ) * r := by
          have : (1 : ℝ) ≤ 10 * √(n : ℝ) := by linarith
          exact (one_mul r).symm.trans_le (mul_le_mul_of_nonneg_right this hr.le)
        linarith
      linarith
    · have h2 : 8 * parabolicTimeScale n Lam₁ * r ^ 2 ≤
          8 * parabolicTimeScale n Lam₁ * (2 * r) ^ 2 := by
        have hpos : 0 ≤ 8 * parabolicTimeScale n Lam₁ * r ^ 2 := by positivity
        linarith
      linarith [ht.1]
  have hw_mvt : ∀ (k : Fin N) (z : Euc n × ℝ), z ∈ Q1 →
      ∃ c ∈ Ioo (-h) h, w_diff k z.1 z.2 = W k.succ (z.1 + c • γ k, z.2) := by
    intro k z hz
    simp only [W, evansKrylovFuncs_succ]
    refine second_diff_eq_quadForm_hessian (f := fun y ↦ u y z.2) hh fun s hs ↦ ?_
    have hmem : (z.1 + s • γ k, z.2) ∈ Q2 := hshift_Q2 k z s hz (abs_le.mpr hs)
    exact ((hu_sm _ hmem).comp (z.1 + s • γ k)
      (contDiffAt_id.prodMk contDiffAt_const)).of_le (natCast_le_infty_ho 2)
  have hg_c2 : ∀ j, ∀ z ∈ Q1, ContDiffAt ℝ 2 (uncurry (g j)) z := by
    intro j; refine Fin.cases ?_ (fun k ↦ ?_) j
    · intro z hz
      exact (contDiffAt_const.add (contDiffAt_deriv_slice (hu_sm z (hQ1_sub_Q2 hz)))).of_le
        (natCast_le_infty_ho 2)
    · intro z hz
      have hcd0 : ContDiffAt ℝ ∞ (uncurry u) z := hu_sm z (hQ1_sub_Q2 hz)
      have hcdp : ContDiffAt ℝ ∞ (fun w : Euc n × ℝ ↦ u (w.1 + h • γ k) w.2) z :=
        (hu_sm _ (hshift_Q2 k z h hz (by rw [abs_of_pos hh]))).comp z
          ((contDiffAt_fst.add contDiffAt_const).prodMk contDiffAt_snd)
      have hcdm : ContDiffAt ℝ ∞ (fun w : Euc n × ℝ ↦ u (w.1 - h • γ k) w.2) z := by
        have hm := hshift_Q2 k z (-h) hz (by rw [abs_neg, abs_of_pos hh])
        rw [neg_smul, ← sub_eq_add_neg] at hm
        exact (hu_sm _ hm).comp z ((contDiffAt_fst.sub contDiffAt_const).prodMk contDiffAt_snd)
      exact (contDiffAt_const.sub
        (((hcdp.add hcdm).sub (contDiffAt_const.mul hcd0)).div_const (h ^ 2))).of_le
        (natCast_le_infty_ho 2)
  have hg_nn : ∀ j, ∀ z ∈ Q1, 0 ≤ g j z.1 z.2 := by
    intro j; refine Fin.cases ?_ (fun k ↦ ?_) j
    · intro z hz
      have hle := hW_le_M 0 z (hQ1_sub_Q2 hz)
      simp only [W, evansKrylovFuncs_zero] at hle
      dsimp only [g, v₀]; rw [Fin.cons_zero]; linarith
    · intro z hz
      obtain ⟨c, hc, hce⟩ := hw_mvt k z hz
      have hmem : (z.1 + c • γ k, z.2) ∈ Q2 := hshift_Q2 k z c hz (abs_le.mpr ⟨hc.1.le, hc.2.le⟩)
      have hle := hW_le_M k.succ _ hmem
      dsimp only [g, v_k]; rw [Fin.cons_succ]; linarith
  have hwh_all : ∀ j : Fin (N + 1),
      (⨍ z in Qbot, (g j z.1 z.2) ^ p₀) ^ p₀⁻¹ ≤
        C_wh * ((M j - M' j) +
          if j = 0 then L_F * (1 + M₂) * r else E + 4 * C_F * (r ^ 3 / h ^ 2)) := by
    intro j; refine Fin.cases ?_ (fun k ↦ ?_) j
    · simp only [↓reduceIte]
      let F_flat : Jet5 n → ℝ := fun q ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2
      let a_t : Euc n → ℝ → Mat n := fun y s ↦
        matrixPartialDeriv (F y (c s) (u y s) (gradient (fun w ↦ u w s) y))
          (hessianMatrix (fun w ↦ u w s) y)
      let b_t : Euc n → ℝ → Euc n := fun y s ↦
        ∑ i : Fin n,
          (fderiv ℝ F_flat (y, c s, u y s, gradient (fun w ↦ u w s) y,
            hessianMatrix (fun w ↦ u w s) y)
            (0, 0, 0, EuclideanSpace.single i (1 : ℝ), 0)) •
            EuclideanSpace.single i (1 : ℝ)
      have htpde : ∀ z ∈ Q1, ‖b_t z.1 z.2‖ ≤ L_F ∧
          -(L_F * (1 + M₂)) ≤ deriv (v₀ z.1) z.2 -
            (∑ i, ∑ j, a_t z.1 z.2 i j * hessianMatrix (fun y ↦ v₀ y z.2) z.1 i j) -
            ⟪b_t z.1 z.2, gradient (fun y ↦ v₀ y z.2) z.1⟫ := fun z hz ↦ by
        have hz2 : z ∈ Q2 := hQ1_sub_Q2 hz
        have hz2' : z.1 ∈ closedBall x_c (10 * √(n : ℝ) * (2 * r)) ∧
            z.2 ∈ Icc (t_c - 8 * parabolicTimeScale n Lam₁ * (2 * r) ^ 2) t_c := by
          dsimp only [Q2] at hz2; rw [parabolicCylinder_eq] at hz2; exact hz2
        have hlt_ab : t_c - 8 * parabolicTimeScale n Lam₁ * (2 * r) ^ 2 < t_c := by
          have hpos : 0 < 8 * parabolicTimeScale n Lam₁ * (2 * r) ^ 2 := by positivity
          linarith
        have hth := hthick _ (hjet_Kp z hz2)
        refine ⟨hth.2.2.2, param_time_deriv_supersol_pde (hc z hz2).1 (hc z hz2).2 hlt_ab hz2'.2 hΩ hF_sm (hu_sm z hz2)
          (hK_sub (hu_jet z hz2))
          (fun s hs ↦ hu_pde (z.1, s) (by
            rw [parabolicCylinder_eq]; exact ⟨hz2'.1, hs⟩))
          hth.2.1 hth.2.2.1 (hcomp_bd z hz2).2.2.1⟩
      have hres := hwh (u := v₀) (a := a_t) (b := b_t) (x_c := x_c) (t_c := t_c) (r := r)
        (F₀ := L_F * (1 + M₂)) hr (by positivity)
        (fun z hz ↦ hg_c2 0 z hz) (fun z hz ↦ hg_nn 0 z hz)
        (fun z hz ↦ (isUniformlyParabolicMatrix_iff.mp (hu_par z (hQ1_sub_Q2 hz))).2.2.1)
        (fun z hz ξ ↦ by
          have hq := ((isUniformlyParabolicMatrix_iff.mp (hu_par z (hQ1_sub_Q2 hz))).2.2.2 ξ).1
          have hnn : 0 ≤ (lam₀ / 2) * ‖ξ‖ ^ 2 := by positivity
          dsimp only [lam₁]; linarith)
        (fun z hz ξ ↦ by
          have hq := ((isUniformlyParabolicMatrix_iff.mp (hu_par z (hQ1_sub_Q2 hz))).2.2.2 ξ).2
          have hnn : 0 ≤ (lam₀ / 2) * ‖ξ‖ ^ 2 := by positivity
          dsimp only [Lam₁]; linarith)
        (fun z hz ↦ by
          have hb := (htpde z hz).1
          have hr3 : r ≤ parabolicMaxDrift lam₁ / (8 * √(n : ℝ) * (L_F + 1)) :=
            hr_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
          have hmul := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * √(n : ℝ) * (L_F + 1))).mp hr3
          rw [le_div_iff₀ (by positivity : (0 : ℝ) < 8 * √(n : ℝ))]
          have h1 : r * ‖b_t z.1 z.2‖ * (8 * √(n : ℝ)) ≤ r * (L_F + 1) * (8 * √(n : ℝ)) := by
            have hrb : r * ‖b_t z.1 z.2‖ ≤ r * (L_F + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) hr.le
            exact mul_le_mul_of_nonneg_right hrb (by positivity)
          have h2 : r * (L_F + 1) * (8 * √(n : ℝ)) = r * (8 * √(n : ℝ) * (L_F + 1)) := by ring
          linarith)
        (fun z hz ↦ (htpde z hz).2)
        (x := (z_max 0).1) (t := (z_max 0).2) (hQs_sub_Qtop (hz_max_mem 0))
      have hv0_val : v₀ (z_max 0).1 (z_max 0).2 = M 0 - M' 0 := by
        have h0 := hz_max_eq 0
        simp only [W, evansKrylovFuncs_zero] at h0
        dsimp only [v₀]; linarith
      rw [hv0_val] at hres
      refine hres.trans (mul_le_mul_of_nonneg_left ?_ hC_wh_pos.le)
      have hr2 : r ^ 2 ≤ r := by nlinarith
      have hm := mul_le_mul_of_nonneg_right hr2 (by positivity : 0 ≤ L_F * (1 + M₂))
      linarith
    · simp only [Fin.succ_ne_zero, ↓reduceIte]
      have hres := hwh (u := v_k k) (a := A₀) (b := fun _ _ ↦ 0) (x_c := x_c) (t_c := t_c)
        (r := r) (F₀ := 4 * (C_F * r) / h ^ 2) hr (by positivity)
        (fun z hz ↦ hg_c2 k.succ z hz) (fun z hz ↦ hg_nn k.succ z hz)
        (fun z hz ↦ (isUniformlyParabolicMatrix_iff.mp (hF0_prop z (hQ1_sub_Q2 hz)).2.2).2.2.1)
        (fun z hz ξ ↦ ((isUniformlyParabolicMatrix_iff.mp
          (hF0_prop z (hQ1_sub_Q2 hz)).2.2).2.2.2 ξ).1)
        (fun z hz ξ ↦ ((isUniformlyParabolicMatrix_iff.mp
          (hF0_prop z (hQ1_sub_Q2 hz)).2.2).2.2.2 ξ).2)
        (fun _ _ ↦ by
          rw [norm_zero, mul_zero]
          exact div_nonneg (parabolicMaxDrift_pos hlam₁).le (by positivity))
        (fun z hz ↦ by
          have hz2 := hQ1_sub_Q2 hz
          have hzp := hshift_Q2 k z h hz (by rw [abs_of_pos hh])
          have hzm : (z.1 - h • γ k, z.2) ∈ Q2 := by
            have hm := hshift_Q2 k z (-h) hz (by rw [abs_neg, abs_of_pos hh])
            rwa [neg_smul, ← sub_eq_add_neg] at hm
          exact param_second_diff_supersol_pde hh hΩ hΩ_conv hF_sm hF_conc
            (hu_sm z hz2) (hu_sm _ hzp) (hu_sm _ hzm)
            (hF0_prop z hz2).1 (hF0_prop _ hzp).1 (hF0_prop _ hzm).1
            (hF0_prop z hz2).2.1 (hF0_prop _ hzp).2.1 (hF0_prop _ hzm).2.1)
        (x := (z_max k.succ).1) (t := (z_max k.succ).2) (hQs_sub_Qtop (hz_max_mem k.succ))
      have hvk_top : v_k k (z_max k.succ).1 (z_max k.succ).2 ≤ (M k.succ - M' k.succ) + E := by
        obtain ⟨c, hc, hce⟩ := hw_mvt k (z_max k.succ)
          (hQtop_sub_Q1 (hQs_sub_Qtop (hz_max_mem k.succ)))
        have hmod := hE_mod k (z_max k.succ) c (hQtop_sub_Q1 (hQs_sub_Qtop (hz_max_mem k.succ)))
          (abs_le.mpr ⟨hc.1.le, hc.2.le⟩)
        have hmax := hz_max_eq k.succ
        dsimp only [v_k]; rw [hce]
        linarith [(abs_le.mp hmod).1]
      refine hres.trans (mul_le_mul_of_nonneg_left ?_ hC_wh_pos.le)
      have halg : r ^ 2 * (4 * (C_F * r) / h ^ 2) = 4 * C_F * (r ^ 3 / h ^ 2) := by ring
      linarith
  have hMi_bound : ∀ i₀ : Fin (N + 1),
      M i₀ - m' i₀ ≤ C₃ * (∑ j : Fin (N + 1), (M j - M' j)) + C₄ * (E + r ^ 3 / h ^ 2) := by
    intro i₀
    let z' := z_min i₀
    have hz'_Q2 : z' ∈ Q2 := hQs_sub_Q2 (hz_min_mem i₀)
    have hL_nn : 0 ≤ M i₀ - m' i₀ := by
      rw [← hz_min_eq i₀]; linarith [hW_le_M i₀ z' hz'_Q2]
    refine osc_contraction_average_step hn hLam₁ hp₀_pos hp₀_le1 hδ₁'_pos hδ₁'₂' hC_wh_pos
      hC_F_nn hLF_nn hM₂ hr hh hh_le hE hL_nn hg_c2 hg_nn hwh_all fun z hz ↦ ?_
    have hz1 : z ∈ Q1 := hQbot_sub_Q1 hz
    have hz2 : z ∈ Q2 := hQ1_sub_Q2 hz1
    let R := hessianMatrix (fun y ↦ u y z.2) z.1
    let R' := hessianMatrix (fun y ↦ u y z'.2) z'.1
    have hR_s : R.IsSymm := (mem_parabolicJetSubset.mp (hjet_Kp z hz2)).2.1
    have hR'_s : R'.IsSymm := (mem_parabolicJetSubset.mp (hjet_Kp z' hz'_Q2)).2.1
    have hF0_diff : DifferentiableAt ℝ F₀ R := by
      have hΩR := (hF0_prop z hz2).1
      have hflat := ((hF_sm _ hΩR).contDiffAt (hΩ.mem_nhds hΩR)).differentiableAt (by simp)
      have hmap : DifferentiableAt ℝ
          (fun M : Mat n ↦ (x_c, c t_c, u x_c t_c, gradient (fun y ↦ u y t_c) x_c, M)) R :=
        (differentiableAt_const _).prodMk ((differentiableAt_const _).prodMk
          ((differentiableAt_const _).prodMk
            ((differentiableAt_const _).prodMk differentiableAt_id)))
      change DifferentiableAt ℝ ((fun q : Jet5 n ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) ∘
        fun M : Mat n ↦ (x_c, c t_c, u x_c t_c, gradient (fun y ↦ u y t_c) x_c, M)) R
      exact hflat.comp R hmap
    have hfo := concave_first_order_le hF0_diff hR_s hR'_s
      (hF_conc _ _ _ _ R R' hR_s hR'_s (hΩ_conv _ _ _ _ R R' hR_s hR'_s
        (hF0_prop z hz2).1 (hF0_prop z' hz'_Q2).1))
    have hA_par := isUniformlyParabolicMatrix_iff.mp (hF0_prop z hz2).2.2
    obtain ⟨c, hc_bd, hc_eq⟩ := hdecomp (A₀ z.1 z.2) hA_par.2.2.1 (fun ξ ↦ by
      simpa only [quadForm_eq] using hA_par.2.2.2 ξ)
    have htr_c : ∑ a : Fin n, ∑ b : Fin n, A₀ z.1 z.2 a b * (R' - R) a b =
        ∑ k : Fin N, c k * (W k.succ z' - W k.succ z) := by
      calc ∑ a : Fin n, ∑ b : Fin n, A₀ z.1 z.2 a b * (R' - R) a b
          = ∑ a : Fin n, ∑ b : Fin n, ∑ k : Fin N,
              c k * (γ k a * γ k b) * (R' a b - R a b) :=
            Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
              rw [hc_eq a b, Finset.sum_mul, Matrix.sub_apply]
        _ = ∑ k : Fin N, ∑ a : Fin n, ∑ b : Fin n,
              c k * (γ k a * γ k b) * (R' a b - R a b) := by
            conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
        _ = ∑ k : Fin N, c k * (W k.succ z' - W k.succ z) :=
            Finset.sum_congr rfl fun k _ ↦ by
              simp only [W, evansKrylovFuncs_succ, quadForm_eq, ← Finset.sum_sub_distrib,
                Finset.mul_sum]
              exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
                dsimp only [R', R]; ring
    have hdt_diff : -(W 0 z' - W 0 z) - 2 * C_F * r ≤ F₀ R' - F₀ R := by
      rcases abs_le.mp (hF0_prop z hz2).2.1 with ⟨_, hzu⟩
      rcases abs_le.mp (hF0_prop z' hz'_Q2).2.1 with ⟨hz'l, _⟩
      simp only [W, evansKrylovFuncs_zero]; linarith
    let c_ext : Fin (N + 1) → ℝ := Fin.cons 1 c
    have hc_ext_bd : ∀ j : Fin (N + 1), δ₁' ≤ c_ext j ∧ c_ext j ≤ δ₂' := fun j ↦
      Fin.cases ⟨min_le_left _ _, le_max_left _ _⟩
        (fun k ↦ ⟨(min_le_right _ _).trans (hc_bd k).1, (hc_bd k).2.trans (le_max_right _ _)⟩) j
    have hsum_ineq : 0 ≤ (∑ j : Fin (N + 1), c_ext j * (W j z' - W j z)) + 2 * C_F * r := by
      rw [Fin.sum_univ_succ]
      simp only [c_ext, Fin.cons_zero, Fin.cons_succ, one_mul]
      linarith
    have hrearr : ∑ j : Fin (N + 1), c_ext j * (M j - W j z') ≤
        (∑ j : Fin (N + 1), c_ext j * (M j - W j z)) + 2 * C_F * r := by
      have hsub : (∑ j : Fin (N + 1), c_ext j * (M j - W j z)) -
          (∑ j : Fin (N + 1), c_ext j * (M j - W j z')) =
          ∑ j : Fin (N + 1), c_ext j * (W j z' - W j z) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      linarith
    have hlhs : δ₁' * (M i₀ - m' i₀) ≤ ∑ j : Fin (N + 1), c_ext j * (M j - W j z') := by
      have hterm : δ₁' * (M i₀ - m' i₀) ≤ c_ext i₀ * (M i₀ - W i₀ z') := by
        rw [hz_min_eq i₀]
        exact mul_le_mul_of_nonneg_right (hc_ext_bd i₀).1 hL_nn
      exact hterm.trans (Finset.single_le_sum (fun j _ ↦
        mul_nonneg (hδ₁'_pos.le.trans (hc_ext_bd j).1) (sub_nonneg.mpr (hW_le_M j z' hz'_Q2)))
        (Finset.mem_univ i₀))
    have hrhs : ∑ j : Fin (N + 1), c_ext j * (M j - W j z) ≤
        δ₂' * (∑ j : Fin (N + 1), (M j - W j z)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_right (hc_ext_bd j).2 (sub_nonneg.mpr (hW_le_M j z hz2))
    have hMW_le_g : ∑ j : Fin (N + 1), (M j - W j z) ≤
        (∑ j : Fin (N + 1), g j z.1 z.2) + (N : ℝ) * E := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      have h0 : M 0 - W 0 z = g 0 z.1 z.2 := by
        simp only [W, evansKrylovFuncs_zero, g, Fin.cons_zero, v₀]; ring
      have hk : ∑ k : Fin N, (M k.succ - W k.succ z) ≤
          (∑ k : Fin N, g k.succ z.1 z.2) + (N : ℝ) * E := by
        calc ∑ k : Fin N, (M k.succ - W k.succ z)
            ≤ ∑ k : Fin N, (g k.succ z.1 z.2 + E) := Finset.sum_le_sum fun k _ ↦ by
              obtain ⟨c, hc, hce⟩ := hw_mvt k z hz1
              have hmod := hE_mod k z c hz1 (abs_le.mpr ⟨hc.1.le, hc.2.le⟩)
              dsimp only [g, v_k]; rw [Fin.cons_succ, hce]
              linarith [(abs_le.mp hmod).2]
          _ = (∑ k : Fin N, g k.succ z.1 z.2) + (N : ℝ) * E := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul]
      linarith
    have hdiv : M i₀ - m' i₀ ≤
        (δ₂' / δ₁') * (∑ j : Fin (N + 1), (M j - W j z)) + (2 * C_F / δ₁') * r := by
      rw [show (δ₂' / δ₁') * (∑ j, (M j - W j z)) + (2 * C_F / δ₁') * r =
        (δ₂' * (∑ j, (M j - W j z)) + 2 * C_F * r) / δ₁' by ring]
      exact (le_div_iff₀ hδ₁'_pos).mpr (by linarith)
    have hδ_ratio : 0 ≤ δ₂' / δ₁' := div_nonneg (hδ₁'_pos.le.trans hδ₁'₂') hδ₁'_pos.le
    have hmul_g := mul_le_mul_of_nonneg_left hMW_le_g hδ_ratio
    linarith
  have hM_ge_M' : ∀ j, 0 ≤ M j - M' j := fun j ↦ by
    rw [← hz_max_eq j]; linarith [hW_le_M j (z_max j) (hQs_sub_Q2 (hz_max_mem j))]
  have hm'_ge_m : ∀ j, 0 ≤ m' j - m j := fun j ↦ by
    rw [← hz_min_eq j]; linarith [hm_le_W j (z_min j) (hQs_sub_Q2 (hz_min_mem j))]
  have hgoal_eq1 : ∑ j : Fin (N + 1), parabolicOscillation (W j) Qs =
      ∑ j : Fin (N + 1), (M' j - m' j) :=
    Finset.sum_congr rfl fun j _ ↦ parabolicOscillation_def (W j) Qs
  have hgoal_eq2 : ∑ j : Fin (N + 1), parabolicOscillation (W j) Q2 =
      ∑ j : Fin (N + 1), (M j - m j) :=
    Finset.sum_congr rfl fun j _ ↦ parabolicOscillation_def (W j) Q2
  rw [hgoal_eq1, hgoal_eq2]
  exact osc_contraction_algebra hK₁_ge2 (le_max_right _ _) hM_ge_M' hm'_ge_m hMi_bound


end TauCeti.PDE
end
