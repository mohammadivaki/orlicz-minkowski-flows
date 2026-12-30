/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-PaperLib.
Adapted from PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov.ParabolicJet.
The time argument of the operator is replaced by a differentiable
parameter whose derivative is bounded in absolute value by one.
-/
module

public import PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov.ParabolicJet
import all PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov.ParabolicJet
import PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov.InitialGluing

/-! # The differentiated equation with a time-dependent parameter -/

public section
noncomputable section

namespace TauCeti.PDE

open Filter Function Matrix MeasureTheory Metric Set Topology
open scoped ContDiff Matrix.Norms.Elementwise RealInnerProductSpace

variable {n : ℕ}

set_option maxHeartbeats 1400000

/-- The factor from the chain rule is bounded in absolute value by one. -/
theorem param_time_deriv_supersol_pde
    {Ω_jet : Set (EuclideanSpace ℝ (Fin n) × ℝ × ℝ × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin n) (Fin n) ℝ)}
    {F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {x : EuclideanSpace ℝ (Fin n)} {t a b M₀ L_F M₂ : ℝ}
    {c : ℝ → ℝ} (hc : DifferentiableAt ℝ c t) (hdc : |deriv c t| ≤ 1)
    (hab : a < b) (ht : t ∈ Icc a b) (hΩ : IsOpen Ω_jet)
    (hF_sm : ContDiffOn ℝ ∞
      (fun q : _ × _ × _ × _ × _ ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) Ω_jet)
    (hu : ContDiffAt ℝ ∞ (uncurry u) (x, t))
    (hjet : (x, c t, u x t, gradient (fun y ↦ u y t) x, hessianMatrix (fun y ↦ u y t) x) ∈ Ω_jet)
    (hpde : ∀ s ∈ Icc a b, deriv (u x) s =
      F x (c s) (u x s) (gradient (fun y ↦ u y s) x) (hessianMatrix (fun y ↦ u y s) x))
    (hLt : |fderiv ℝ (fun p : _ × _ × _ × _ × _ ↦ F p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (x, c t, u x t, gradient (fun y ↦ u y t) x, hessianMatrix (fun y ↦ u y t) x)
      (0, 1, 0, 0, 0)| ≤ L_F)
    (hLz : |fderiv ℝ (fun p : _ × _ × _ × _ × _ ↦ F p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (x, c t, u x t, gradient (fun y ↦ u y t) x, hessianMatrix (fun y ↦ u y t) x)
      (0, 0, 1, 0, 0)| ≤ L_F)
    (hdt_bd : |deriv (u x) t| ≤ M₂) :
    let F_flat : EuclideanSpace ℝ (Fin n) × ℝ × ℝ × EuclideanSpace ℝ (Fin n) ×
        Matrix (Fin n) (Fin n) ℝ → ℝ := fun q ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2;
    let q := (x, c t, u x t, gradient (fun y ↦ u y t) x, hessianMatrix (fun y ↦ u y t) x);
    let b_vec : EuclideanSpace ℝ (Fin n) :=
      ∑ i : Fin n, (fderiv ℝ F_flat q (0, 0, 0, EuclideanSpace.single i (1 : ℝ), 0)) •
        EuclideanSpace.single i (1 : ℝ);
    let v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y s ↦ M₀ + deriv (u y) s;
    -(L_F * (1 + M₂)) ≤ deriv (v x) t -
      (∑ i : Fin n, ∑ j : Fin n,
        matrixPartialDeriv (F x (c t) (u x t) (gradient (fun y ↦ u y t) x))
          (hessianMatrix (fun y ↦ u y t) x) i j * hessianMatrix (fun y ↦ v y t) x i j) -
      ⟪b_vec, gradient (fun y ↦ v y t) x⟫ := by
  intro F_flat q b_vec v
  let γ : ℝ → Jet5 n := fun s ↦
    (x, c s, u x s, gradient (fun y ↦ u y s) x, hessianMatrix (fun y ↦ u y s) x)
  have hu_t : DifferentiableAt ℝ (u x) t :=
    (hu.comp t (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  have hγ_d : HasDerivAt γ
      (0, deriv c t, deriv (u x) t, gradient (fun y ↦ deriv (u y) t) x,
        hessianMatrix (fun y ↦ deriv (u y) t) x) t :=
    (hasDerivAt_const t x).prodMk (hc.hasDerivAt.prodMk
      (hu_t.hasDerivAt.prodMk ((hasDerivAt_gradient_time hu).prodMk
        (hasDerivAt_hessianMatrix_time hu))))
  have hF_diff : DifferentiableAt ℝ F_flat q :=
    ((hF_sm q hjet).contDiffAt (hΩ.mem_nhds hjet)).differentiableAt (by simp)
  have hR_d : HasDerivAt (F_flat ∘ γ)
      (fderiv ℝ F_flat q (0, deriv c t, deriv (u x) t, gradient (fun y ↦ deriv (u y) t) x,
        hessianMatrix (fun y ↦ deriv (u y) t) x)) t :=
    hF_diff.hasFDerivAt.comp_hasDerivAt t hγ_d
  have hL_d : HasDerivAt (fun s ↦ deriv (u x) s) (deriv (fun s ↦ deriv (u x) s) t) t :=
    (((contDiffAt_deriv_slice hu).comp t (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
      (by simp)).hasDerivAt
  have hEq : deriv (fun s ↦ deriv (u x) s) t =
      fderiv ℝ F_flat q (0, deriv c t, deriv (u x) t, gradient (fun y ↦ deriv (u y) t) x,
        hessianMatrix (fun y ↦ deriv (u y) t) x) := by
    have hL_w : HasDerivWithinAt (fun s ↦ deriv (u x) s) (deriv (fun s ↦ deriv (u x) s) t)
        (Icc a b) t := hL_d.hasDerivWithinAt
    have hR_w : HasDerivWithinAt (fun s ↦ deriv (u x) s)
        (fderiv ℝ F_flat q (0, deriv c t, deriv (u x) t, gradient (fun y ↦ deriv (u y) t) x,
          hessianMatrix (fun y ↦ deriv (u y) t) x)) (Icc a b) t :=
      hR_d.hasDerivWithinAt.congr (fun s hs ↦ hpde s hs) (hpde t ht)
    exact (uniqueDiffOn_Icc hab t ht).eq_deriv _ hL_w hR_w
  let dp : Euc n := gradient (fun y ↦ deriv (u y) t) x
  let dR : Mat n := hessianMatrix (fun y ↦ deriv (u y) t) x
  have hsplit : ((0, deriv c t, deriv (u x) t, dp, dR) : Jet5 n) =
      (deriv c t) • (0, 1, 0, 0, 0) + (deriv (u x) t) • (0, 0, 1, 0, 0) + (0, 0, 0, dp, 0) +
        (0, 0, 0, 0, dR) := by
    ext <;> simp
  have hdp_decomp : ((0, 0, 0, dp, 0) : Jet5 n) =
      ∑ i : Fin n, dp i • ((0, 0, 0, EuclideanSpace.single i (1 : ℝ), 0) : Jet5 n) := by
    refine Prod.ext (by simp [Prod.fst_sum]) (Prod.ext (by simp [Prod.fst_sum, Prod.snd_sum])
      (Prod.ext (by simp [Prod.fst_sum, Prod.snd_sum])
        (Prod.ext ?_ (by simp [Prod.snd_sum]))))
    simpa [Prod.fst_sum, Prod.snd_sum] using euc_basis_decomp dp
  have hdR_decomp : ((0, 0, 0, 0, dR) : Jet5 n) =
      ∑ i : Fin n, ∑ j : Fin n, dR i j • ((0, 0, 0, 0, Matrix.single i j (1 : ℝ)) : Jet5 n) := by
    refine Prod.ext (by simp [Prod.fst_sum]) (Prod.ext (by simp [Prod.fst_sum, Prod.snd_sum])
      (Prod.ext (by simp [Prod.fst_sum, Prod.snd_sum])
        (Prod.ext (by simp [Prod.fst_sum, Prod.snd_sum]) ?_)))
    simpa [Prod.snd_sum] using mat_basis_decomp dR
  have hmat_term : fderiv ℝ F_flat q (0, 0, 0, 0, dR) =
      ∑ i : Fin n, ∑ j : Fin n,
        matrixPartialDeriv (F x (c t) (u x t) (gradient (fun y ↦ u y t) x))
          (hessianMatrix (fun y ↦ u y t) x) i j * dR i j := by
    rw [hdR_decomp, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, smul_eq_mul, fderiv_jet5_single_eq_matrixPartialDeriv hF_diff i j, mul_comm]
  have hp_term : fderiv ℝ F_flat q (0, 0, 0, dp, 0) = ⟪b_vec, dp⟫ := by
    rw [hdp_decomp, map_sum]
    dsimp only [b_vec]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, inner_smul_left, EuclideanSpace.inner_single_left]
    simp [mul_comm]
  have hv_dt : deriv (v x) t = deriv (fun s ↦ deriv (u x) s) t := by
    dsimp only [v]; exact deriv_const_add M₀
  have hdt_x_cd : ContDiffAt ℝ ∞ (fun y : Euc n ↦ deriv (u y) t) x :=
    (contDiffAt_deriv_slice hu).comp x (contDiffAt_id.prodMk contDiffAt_const)
  have hv_grad : gradient (fun y ↦ v y t) x = dp := by
    dsimp only [v, dp]
    have hadd : (fun y ↦ M₀ + deriv (u y) t) = (fun _ ↦ M₀) + (fun y ↦ deriv (u y) t) := rfl
    rw [hadd, TauCeti.gradient_add (differentiableAt_const M₀)
      (hdt_x_cd.differentiableAt (by simp))]
    simp [gradient]
  have hv_hess : hessianMatrix (fun y ↦ v y t) x = dR := by
    dsimp only [v, dR]
    have hadd : (fun y ↦ M₀ + deriv (u y) t) = (fun _ ↦ M₀) + (fun y ↦ deriv (u y) t) := rfl
    rw [hadd, hessianMatrix_add contDiffAt_const (hdt_x_cd.of_le (natCast_le_infty 2)),
      hessianMatrix_const, zero_add]
  have hEq2 : deriv (v x) t -
      (∑ i : Fin n, ∑ j : Fin n,
        matrixPartialDeriv (F x (c t) (u x t) (gradient (fun y ↦ u y t) x))
          (hessianMatrix (fun y ↦ u y t) x) i j * hessianMatrix (fun y ↦ v y t) x i j) -
      ⟪b_vec, gradient (fun y ↦ v y t) x⟫ =
      deriv c t * fderiv ℝ F_flat q (0, 1, 0, 0, 0) +
        deriv (u x) t * fderiv ℝ F_flat q (0, 0, 1, 0, 0) := by
    rw [hv_dt, hv_grad, hv_hess, hEq, hsplit, map_add, map_add, map_add, map_smul, smul_eq_mul,
      map_smul, smul_eq_mul, hp_term, hmat_term]
    ring
  rw [hEq2]
  have hprod : |deriv (u x) t * fderiv ℝ F_flat q (0, 0, 1, 0, 0)| ≤ L_F * M₂ := by
    rw [abs_mul, mul_comm L_F M₂]
    exact mul_le_mul hdt_bd hLz (abs_nonneg _) ((abs_nonneg _).trans hdt_bd)
  have hpt : |deriv c t * fderiv ℝ F_flat q (0, 1, 0, 0, 0)| ≤ L_F := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hdc).trans hLt
  rcases abs_le.mp hpt with ⟨h1l, _⟩
  rcases abs_le.mp hprod with ⟨h2l, _⟩
  linarith

/-- The value of the parameter and the time of the frozen jet may differ. -/
theorem param_second_diff_supersol_pde
    {Ω_jet : Set (EuclideanSpace ℝ (Fin n) × ℝ × ℝ × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin n) (Fin n) ℝ)}
    {F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {x x_c e : EuclideanSpace ℝ (Fin n)} {t t_c v_c h M_k C_err : ℝ}
    (hh : 0 < h) (hΩ : IsOpen Ω_jet)
    (hΩ_conv : ∀ x' t' z' p' (R₁ R₂ : Matrix (Fin n) (Fin n) ℝ), R₁.IsSymm → R₂.IsSymm →
      (x', t', z', p', R₁) ∈ Ω_jet → (x', t', z', p', R₂) ∈ Ω_jet →
      ∀ θ ∈ Icc (0 : ℝ) 1, (x', t', z', p', (1 - θ) • R₁ + θ • R₂) ∈ Ω_jet)
    (hF_sm : ContDiffOn ℝ ∞
      (fun q : _ × _ × _ × _ × _ ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) Ω_jet)
    (hF_conc : ∀ x' t' z' p' (R₁ R₂ : Matrix (Fin n) (Fin n) ℝ), R₁.IsSymm → R₂.IsSymm →
      (∀ θ ∈ Icc (0 : ℝ) 1, (x', t', z', p', (1 - θ) • R₁ + θ • R₂) ∈ Ω_jet) →
      ∀ θ ∈ Icc (0 : ℝ) 1,
        (1 - θ) * F x' t' z' p' R₁ + θ * F x' t' z' p' R₂ ≤
          F x' t' z' p' ((1 - θ) • R₁ + θ • R₂))
    (hu0 : ContDiffAt ℝ ∞ (uncurry u) (x, t))
    (hu_p : ContDiffAt ℝ ∞ (uncurry u) (x + h • e, t))
    (hu_m : ContDiffAt ℝ ∞ (uncurry u) (x - h • e, t))
    (hΩ_0 : (x_c, v_c, u x_c t_c, gradient (fun y ↦ u y t_c) x_c,
      hessianMatrix (fun y ↦ u y t) x) ∈ Ω_jet)
    (hΩ_p : (x_c, v_c, u x_c t_c, gradient (fun y ↦ u y t_c) x_c,
      hessianMatrix (fun y ↦ u y t) (x + h • e)) ∈ Ω_jet)
    (hΩ_m : (x_c, v_c, u x_c t_c, gradient (fun y ↦ u y t_c) x_c,
      hessianMatrix (fun y ↦ u y t) (x - h • e)) ∈ Ω_jet)
    (herr_0 : |F x_c v_c (u x_c t_c) (gradient (fun y ↦ u y t_c) x_c)
      (hessianMatrix (fun y ↦ u y t) x) - deriv (u x) t| ≤ C_err)
    (herr_p : |F x_c v_c (u x_c t_c) (gradient (fun y ↦ u y t_c) x_c)
      (hessianMatrix (fun y ↦ u y t) (x + h • e)) - deriv (u (x + h • e)) t| ≤ C_err)
    (herr_m : |F x_c v_c (u x_c t_c) (gradient (fun y ↦ u y t_c) x_c)
      (hessianMatrix (fun y ↦ u y t) (x - h • e)) - deriv (u (x - h • e)) t| ≤ C_err) :
    let F₀ : Matrix (Fin n) (Fin n) ℝ → ℝ :=
      F x_c v_c (u x_c t_c) (gradient (fun y ↦ u y t_c) x_c);
    let A₀ : Matrix (Fin n) (Fin n) ℝ :=
      symPart (matrixPartialDeriv F₀ (hessianMatrix (fun y ↦ u y t) x));
    let v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y s ↦
      M_k - (u (y + h • e) s + u (y - h • e) s - 2 * u y s) / h ^ 2;
    -(4 * C_err / h ^ 2) ≤ deriv (v x) t -
      (∑ i : Fin n, ∑ j : Fin n, A₀ i j * hessianMatrix (fun y ↦ v y t) x i j) -
      ⟪(0 : EuclideanSpace ℝ (Fin n)), gradient (fun y ↦ v y t) x⟫ := by
  intro F₀ A₀ v
  let R₀ : Mat n := hessianMatrix (fun y ↦ u y t) x
  let R_p : Mat n := hessianMatrix (fun y ↦ u y t) (x + h • e)
  let R_m : Mat n := hessianMatrix (fun y ↦ u y t) (x - h • e)
  let R_mid : Mat n := (1 - (2⁻¹ : ℝ)) • R_p + (2⁻¹ : ℝ) • R_m
  have hR0_s : R₀.IsSymm :=
    hessianMatrix_isSymm ((hu0.comp x (contDiffAt_id.prodMk contDiffAt_const)).of_le
      (natCast_le_infty 2))
  have hRp_s : R_p.IsSymm :=
    hessianMatrix_isSymm ((hu_p.comp (x + h • e) (contDiffAt_id.prodMk contDiffAt_const)).of_le
      (natCast_le_infty 2))
  have hRm_s : R_m.IsSymm :=
    hessianMatrix_isSymm ((hu_m.comp (x - h • e) (contDiffAt_id.prodMk contDiffAt_const)).of_le
      (natCast_le_infty 2))
  have hRmid_s : R_mid.IsSymm := (hRp_s.smul _).add (hRm_s.smul _)
  have hseg_pm : ∀ θ ∈ Icc (0 : ℝ) 1,
      (x_c, v_c, u x_c t_c, gradient (fun y ↦ u y t_c) x_c, (1 - θ) • R_p + θ • R_m) ∈ Ω_jet :=
    hΩ_conv _ _ _ _ R_p R_m hRp_s hRm_s hΩ_p hΩ_m
  have hΩ_mid : (x_c, v_c, u x_c t_c, gradient (fun y ↦ u y t_c) x_c, R_mid) ∈ Ω_jet :=
    hseg_pm (2⁻¹ : ℝ) ⟨by norm_num, by norm_num⟩
  have hconc_mid : (1 - (2⁻¹ : ℝ)) * F₀ R_p + (2⁻¹ : ℝ) * F₀ R_m ≤ F₀ R_mid :=
    hF_conc _ _ _ _ R_p R_m hRp_s hRm_s hseg_pm (2⁻¹ : ℝ) ⟨by norm_num, by norm_num⟩
  have hF0_diff : DifferentiableAt ℝ F₀ R₀ := by
    have hflat : DifferentiableAt ℝ
        (fun q : Jet5 n ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)
        (x_c, v_c, u x_c t_c, gradient (fun y ↦ u y t_c) x_c, R₀) :=
      ((hF_sm _ hΩ_0).contDiffAt (hΩ.mem_nhds hΩ_0)).differentiableAt (by simp)
    have hmap : DifferentiableAt ℝ
        (fun M : Mat n ↦ (x_c, v_c, u x_c t_c, gradient (fun y ↦ u y t_c) x_c, M)) R₀ :=
      (differentiableAt_const _).prodMk ((differentiableAt_const _).prodMk
        ((differentiableAt_const _).prodMk ((differentiableAt_const _).prodMk differentiableAt_id)))
    change DifferentiableAt ℝ ((fun q : Jet5 n ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) ∘
      fun M : Mat n ↦ (x_c, v_c, u x_c t_c, gradient (fun y ↦ u y t_c) x_c, M)) R₀
    exact hflat.comp R₀ hmap
  have hfo := concave_first_order_le hF0_diff hR0_s hRmid_s
    (hF_conc _ _ _ _ R₀ R_mid hR0_s hRmid_s (hΩ_conv _ _ _ _ R₀ R_mid hR0_s hRmid_s hΩ_0 hΩ_mid))
  have hR_comb : ∀ i j : Fin n, 2 * (R_mid - R₀) i j = (R_p + R_m - (2 : ℝ) • R₀) i j := by
    intro i j
    simp only [R_mid, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hF_ineq : F₀ R_p + F₀ R_m - 2 * F₀ R₀ ≤
      ∑ i : Fin n, ∑ j : Fin n, A₀ i j * (R_p + R_m - (2 : ℝ) • R₀) i j := by
    have hmul2 : 2 * (F₀ R_mid - F₀ R₀) ≤
        ∑ i : Fin n, ∑ j : Fin n, A₀ i j * (R_p + R_m - (2 : ℝ) • R₀) i j := by
      have h1 := mul_le_mul_of_nonneg_left hfo (by norm_num : (0 : ℝ) ≤ 2)
      refine h1.trans_eq ?_
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← hR_comb i j]; ring
    linarith
  have hdt_ineq : deriv (u (x + h • e)) t + deriv (u (x - h • e)) t - 2 * deriv (u x) t ≤
      (∑ i : Fin n, ∑ j : Fin n, A₀ i j * (R_p + R_m - (2 : ℝ) • R₀) i j) + 4 * C_err := by
    rcases abs_le.mp herr_0 with ⟨_, h0u⟩
    rcases abs_le.mp herr_p with ⟨hpl, _⟩
    rcases abs_le.mp herr_m with ⟨hml, _⟩
    linarith
  have hd_u0 : DifferentiableAt ℝ (u x) t :=
    (hu0.comp t (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  have hd_up : DifferentiableAt ℝ (u (x + h • e)) t :=
    (hu_p.comp t (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  have hd_um : DifferentiableAt ℝ (u (x - h • e)) t :=
    (hu_m.comp t (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  have hv_dt : deriv (v x) t =
      -(deriv (u (x + h • e)) t + deriv (u (x - h • e)) t - 2 * deriv (u x) t) / h ^ 2 := by
    have h1 : HasDerivAt (v x)
        (0 - (deriv (u (x + h • e)) t + deriv (u (x - h • e)) t - 2 * deriv (u x) t) / h ^ 2) t :=
      (hasDerivAt_const t M_k).sub
        (((hd_up.hasDerivAt.add hd_um.hasDerivAt).sub (hd_u0.hasDerivAt.const_mul 2)).div_const _)
    rw [h1.deriv]; ring
  have hcd0 : ContDiffAt ℝ 2 (fun y ↦ u y t) x :=
    (hu0.comp x (contDiffAt_id.prodMk contDiffAt_const)).of_le (natCast_le_infty 2)
  have hcdp : ContDiffAt ℝ 2 (fun y ↦ u (y + h • e) t) x := by
    have h1 := (hu_p.comp (x + h • e) (contDiffAt_id.prodMk contDiffAt_const)).of_le
      (natCast_le_infty 2)
    exact h1.comp x (contDiffAt_id.add contDiffAt_const)
  have hcdm : ContDiffAt ℝ 2 (fun y ↦ u (y - h • e) t) x := by
    have h1 := (hu_m.comp (x - h • e) (contDiffAt_id.prodMk contDiffAt_const)).of_le
      (natCast_le_infty 2)
    exact h1.comp x (contDiffAt_id.sub contDiffAt_const)
  have hv_hess : hessianMatrix (fun y ↦ v y t) x = (-(h ^ 2)⁻¹) • (R_p + R_m - (2 : ℝ) • R₀) := by
    have hsub_eq : (fun y ↦ v y t) =
        (fun _ ↦ M_k) + (-(h ^ 2)⁻¹) •
          (((fun y ↦ u (y + h • e) t) + (fun y ↦ u (y - h • e) t)) +
            (-2 : ℝ) • (fun y ↦ u y t)) := by
      funext y; simp only [v, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hcd_sum : ContDiffAt ℝ 2
        ((fun y ↦ u (y + h • e) t) + (fun y ↦ u (y - h • e) t)) x := hcdp.add hcdm
    have hcd_m2 : ContDiffAt ℝ 2 ((-2 : ℝ) • (fun y ↦ u y t)) x := hcd0.const_smul (-2 : ℝ)
    have hcd_comb : ContDiffAt ℝ 2
        ((-(h ^ 2)⁻¹) • (((fun y ↦ u (y + h • e) t) + (fun y ↦ u (y - h • e) t)) +
          (-2 : ℝ) • (fun y ↦ u y t))) x :=
      (hcd_sum.add hcd_m2).const_smul (-(h ^ 2)⁻¹)
    have hplus : hessianMatrix (fun y ↦ u (y + h • e) t) x = R_p :=
      hessianMatrix_comp_add_right (f := fun y ↦ u y t)
    have hminus : hessianMatrix (fun y ↦ u (y - h • e) t) x = R_m := by
      have hrew : (fun y ↦ u (y - h • e) t) = fun y ↦ u (y + -(h • e)) t := by
        funext y; simp [sub_eq_add_neg]
      rw [hrew, hessianMatrix_comp_add_right (f := fun y ↦ u y t), ← sub_eq_add_neg]
    rw [hsub_eq, hessianMatrix_add contDiffAt_const hcd_comb,
      hessianMatrix_const, zero_add, hessianMatrix_smul,
      hessianMatrix_add hcd_sum hcd_m2,
      hessianMatrix_add hcdp hcdm, hessianMatrix_smul, hplus, hminus]
    ext i j
    simp only [R₀, R_p, R_m, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
    ring
  rw [inner_zero_left, sub_zero, hv_dt, hv_hess]
  have htr : ∑ i : Fin n, ∑ j : Fin n,
      A₀ i j * ((-(h ^ 2)⁻¹) • (R_p + R_m - (2 : ℝ) • R₀)) i j =
      -(∑ i : Fin n, ∑ j : Fin n, A₀ i j * (R_p + R_m - (2 : ℝ) • R₀) i j) / h ^ 2 := by
    rw [div_eq_mul_inv, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp only [Matrix.smul_apply, smul_eq_mul]; ring
  rw [htr]
  have hh2 : 0 < h ^ 2 := sq_pos_of_pos hh
  rw [show -(deriv (u (x + h • e)) t + deriv (u (x - h • e)) t - 2 * deriv (u x) t) / h ^ 2 -
      -(∑ i, ∑ j, A₀ i j * (R_p + R_m - (2 : ℝ) • R₀) i j) / h ^ 2 =
      ((∑ i, ∑ j, A₀ i j * (R_p + R_m - (2 : ℝ) • R₀) i j) -
        (deriv (u (x + h • e)) t + deriv (u (x - h • e)) t - 2 * deriv (u x) t)) / h ^ 2 by ring,
    show -(4 * C_err / h ^ 2) = (-4 * C_err) / h ^ 2 by ring]
  exact div_le_div_of_nonneg_right (by linarith) hh2.le

end TauCeti.PDE
end
