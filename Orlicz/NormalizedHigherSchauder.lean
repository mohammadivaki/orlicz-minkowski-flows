/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-PaperLib.
The jet estimate is adapted from PaperLib.Analysis.PDE.EvansKrylov.SchauderStep.
It allows a Lipschitz parameter in the time slot.
-/
module

public import Orlicz.NormalizedHigherHolder
public import ChristoffelMinkowski.SchauderBase
import all PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov.SchauderBootstrap
import all PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov.ParabolicJet
import all PaperLib.Analysis.PDE.EvansKrylov.SchauderStep

/-! # Spatial estimates for a variable parameter

We first apply the parabolic Evans–Krylov estimate on a smaller open set.
The spatial Schauder estimate only uses the Hölder bound of the parameter.
In particular, the constants involve no higher time derivatives of it.
-/

public section
noncomputable section

open Filter Function Matrix Metric Set Topology
open scoped ContDiff Matrix.Norms.Elementwise
open PaperLib.Analysis.PDE.EvansKrylov TauCeti.PDE

namespace ChristoffelMinkowski.SpatialSchauder

variable {n : ℕ} {Ω K : Set (Jets n)} {G : Jets n → ℝ}
    {U P : Set (Space n)} {β l L r : ℝ}

set_option maxHeartbeats 850000
set_option synthInstance.maxSize 1024

private theorem jet_control (hk : IsCompact K) {C_base : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ D : ℝ, ∀ {S : Region n} {u : Scalar n} {c : ℝ → ℝ},
      (∀ z ∈ S, ContDiffAt ℝ ∞ (uncurry u) z) →
      (∀ z ∈ S, variableJet c u z ∈ K) →
      (∀ z ∈ S, ∀ w ∈ S, dist (c z.2) (c w.2) ≤ dist z.2 w.2) →
      (∀ l : List (ParDir n), parWeight l ≤ 2 → HasParHolder β C_base S (parDeriv l (uncurry u))) →
      JetControl K β D S u c := by
  obtain ⟨M,hm⟩ := hk.exists_bound_of_continuousOn (f := id) continuousOn_id
  let K_lip : ℝ := max 1 (max ((n : ℝ) * C_base) C_base)
  have hK_lip_nn : 0 ≤ K_lip := zero_le_one.trans (le_max_left _ _)
  refine ⟨max K_lip (2*M), fun {S u c} hu_sm hu_jet hcl hbd => ⟨hu_jet,?_⟩⟩
  intro z₁ hz₁ z₂ hz₂
  let d := parabolicDist z₁ z₂
  have hd0 : 0 ≤ d := parabolicDist_nonneg z₁ z₂
  have hrp : 0 ≤ d ^ β := Real.rpow_nonneg hd0 β
  rcases le_or_gt d 1 with hd1|hd1
  swap
  · have hM : 0 ≤ M := (norm_nonneg _).trans (hm _ (hu_jet z₁ hz₁))
    calc
      _ ≤ M + M := (norm_sub_le _ _).trans (add_le_add (hm _ (hu_jet z₁ hz₁))
        (hm _ (hu_jet z₂ hz₂)))
      _ = 2*M * 1 := by ring
      _ ≤ _ := mul_le_mul (le_max_right _ _) (Real.one_le_rpow hd1.le hβ0.le) zero_le_one
        (le_trans (by positivity) (le_max_right _ _))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left K_lip (2*M)) hrp)
  have hz_bd := norm_sub_le_parabolicDist_rpow hβ0 hβ1.le hd1
  have hc : ‖c z₁.2 - c z₂.2‖ ≤ ‖z₁.2 - z₂.2‖ := by
    simpa only [dist_eq_norm] using hcl z₁ hz₁ z₂ hz₂
  simp only [variableJet, jet, shifts, jetMap, Prod.mk_sub_mk, Prod.norm_def, max_le_iff]
  refine ⟨((norm_fst_le (z₁ - z₂)).trans hz_bd).trans (by
      simpa using mul_le_mul_of_nonneg_right (le_max_left 1 _) hrp),
    hc.trans (((norm_snd_le (z₁ - z₂)).trans hz_bd).trans (by
      simpa using mul_le_mul_of_nonneg_right (le_max_left 1 _) hrp)),
    (Real.norm_eq_abs _).trans_le (((hbd [] (by simp [parWeight])).2 z₁ hz₁ z₂ hz₂).trans
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hrp)), ?_, ?_⟩
  · let v := gradient (fun y ↦ u y z₁.2) z₁.1 - gradient (fun y ↦ u y z₂.2) z₂.1
    have h1 : ‖v‖ ≤ ∑ i : Fin n, |v i| := by
      conv_lhs => rw [euclideanSpace_decomp v]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ by
        rw [norm_smul, Real.norm_eq_abs, eVec, PiLp.norm_single, norm_one, mul_one])
    refine h1.trans ((Finset.sum_le_sum (g := fun _ ↦ C_base * d ^ β) fun i _ ↦ ?_).trans ?_)
    · have hi := (hbd [Sum.inl i] (by simp [parWeight, dirWeight])).2 z₁ hz₁ z₂ hz₂
      rw [parDeriv_inl_uncurry_of_diff ((hu_sm z₁ hz₁).differentiableAt (by simp)) i,
        parDeriv_inl_uncurry_of_diff ((hu_sm z₂ hz₂).differentiableAt (by simp)) i] at hi
      simpa [v] using hi
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hrp
  · rw [Matrix.norm_le_iff (mul_nonneg hK_lip_nn hrp)]; intro i j
    rw [Matrix.sub_apply, Real.norm_eq_abs]
    have hij := (hbd [Sum.inl i, Sum.inl j] (by simp [parWeight, dirWeight])).2 z₁ hz₁ z₂ hz₂
    rw [parDeriv_inl_inl_uncurry_of_c2 ((hu_sm z₁ hz₁).of_le (by simp)) i j,
      parDeriv_inl_inl_uncurry_of_c2 ((hu_sm z₂ hz₂).of_le (by simp)) i j] at hij
    exact hij.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hrp)

/-- Interior estimates of all spatial orders for a smooth equation with a
concave dependence on the Hessian and a variable Lipschitz parameter. -/
theorem parameter_estimates (hn : 0 < n) (ho : IsOpen Ω) (hg : ContDiffOn ℝ ∞ G Ω)
    (hc : ∀ x t z p (A B : MatField n), (x,t,z,p,A) ∈ Ω → (x,t,z,p,B) ∈ Ω →
      ∀ a ∈ Icc (0 : ℝ) 1, (x,t,z,p,(1-a) • A + a • B) ∈ Ω ∧
        (1-a) * G (x,t,z,p,A) + a * G (x,t,z,p,B) ≤ G (x,t,z,p,(1-a) • A + a • B))
    (hk : IsCompact K) (hi : K ⊆ Ω)
    (hl : 0 < l) (hL : l ≤ L)
    (he : ∀ q ∈ K, IsUniformlyParabolicMatrix l L
      (matrixPartialDeriv (fun R => G (q.1,q.2.1,q.2.2.1,q.2.2.2.1,R)) q.2.2.2.2))
    (hu : IsOpen U) (hp : IsCompact P) (hpu : P ⊆ U) (hr : 0 < r) (m : ℕ) :
    ∃ B ≥ 0, ∀ {u : Scalar n} {c : ℝ → ℝ}, Solves U K G 0 r u c →
      (∀ t ∈ Ioc (0 : ℝ) r, DifferentiableAt ℝ c t ∧ |deriv c t| ≤ 1) →
      (∀ t ∈ Ioc (0 : ℝ) r, ∀ s ∈ Ioc (0 : ℝ) r, dist (c t) (c s) ≤ dist t s) →
      ∀ x ∈ P, ‖iteratedFDeriv ℝ m (fun y => u y r) x‖ ≤ B := by
  obtain ⟨V,hv,hpv,hvu,hvk⟩ := exists_open_between_and_isCompact_closure hp hu hpu
  let F := fun x t z p R => G (x,t,z,p,R)
  let size := fun q : Jets n => |q.2.2.1| + ‖q.2.2.2.1‖ + |G q| +
    (∑ i, ∑ j, |q.2.2.2.2 i j|)
  have hs : ContinuousOn size K := by
    have := hg.continuousOn.mono hi
    unfold size
    fun_prop
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hs
  let M := max 0 C
  have hm : 0 ≤ M := le_max_left _ _
  have hb (q) (hq : q ∈ K) : size q ≤ M :=
    (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le ((hC q hq).trans (le_max_right _ _)))
  obtain ⟨β,C₂,hβ0,hβ1,hC₂,hhold⟩ := param_positiveTime_holder (F := F)
    hn hu hvk hvu ho (fun x t z p A B _ _ ha hb a ha' => (hc x t z p A B ha hb a ha').1)
    hk hi hg (by
      intro x t z p A B _ _ hs a ha
      have hA : (x,t,z,p,A) ∈ Ω := by
        simpa only [sub_zero,one_smul,zero_smul,add_zero] using! hs 0 ⟨le_rfl,zero_le_one⟩
      have hB : (x,t,z,p,B) ∈ Ω := by
        simpa only [sub_self,zero_smul,one_smul,zero_add] using! hs 1 ⟨zero_le_one,le_rfl⟩
      exact (hc x t z p A B hA hB a ha).2) hl hL hm (half_pos hr)
  have hS : Setting V K G β l L := by
    refine ⟨hv,hk,⟨Ω,ho,hi,hg⟩,⟨hβ0,hβ1⟩,hl,hL,fun q hq => ?_⟩
    have hlin : lin G q = matrixPartialDeriv (F q.1 q.2.1 q.2.2.1 q.2.2.2.1) q.2.2.2.2 := by
      ext i j
      exact fderiv_jet5_single_eq_matrixPartialDeriv (F := F)
        ((hg.contDiffAt (ho.mem_nhds (hi hq))).differentiableAt (by simp)) i j
    rw [hlin]
    exact he q hq
  obtain ⟨A,_,hA⟩ := exists_base_hasParHolder hu hvk hvu hm hβ0 hβ1 hC₂ hr
  obtain ⟨D,hD⟩ := jet_control (C_base := A) hk hβ0 hβ1
  obtain ⟨B,hB,h⟩ := hS.estimates D hp hpv (half_pos hr) m
  refine ⟨B,hB,?_⟩
  intro u c hsol hdc hcl
  let S := closure V ×ˢ Icc (0 + r/2) r
  have hsU : S ⊆ U ×ˢ Ioc (0 : ℝ) r :=
    prod_mono hvu (fun _ hx => ⟨by linarith [hx.1],hx.2⟩)
  have hsV : V ×ˢ Ioc (0 + r/2) r ⊆ S := prod_mono subset_closure Ioc_subset_Icc_self
  have hsize (z) (hz : z ∈ U ×ˢ Ioc (0 : ℝ) r) :
      |u z.1 z.2| + ‖gradient (fun y => u y z.2) z.1‖ + |deriv (u z.1) z.2| +
        (∑ i, ∑ j, |hessianMatrix (fun y => u y z.2) z.1 i j|) ≤ M := by
    rw [hsol.equation z hz]
    exact hb _ (hsol.range z hz)
  have hh := hhold 0 r u c (by linarith) hdc hcl hsol.smooth
    (fun x hx t ht => hsol.range (x,t) ⟨hx,ht⟩)
    (fun x hx t ht => hsol.equation (x,t) ⟨hx,ht⟩)
    (fun x hx t ht => he _ (hsol.range (x,t) ⟨hx,ht⟩))
    (fun x hx t ht => hsize (x,t) ⟨hx,ht⟩)
  have hb' := hA 0 r u hsol.smooth (by
    intro z hz
    have h₁ := hsize z hz
    have h₂ : 0 ≤ ∑ i, ∑ j, |hessianMatrix (fun y => u y z.2) z.1 i j| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h₃ := abs_nonneg (u z.1 z.2)
    have h₄ := norm_nonneg (gradient (fun y => u y z.2) z.1)
    have h₅ := abs_nonneg (deriv (u z.1) z.2)
    refine ⟨by linarith, by linarith, (Matrix.norm_le_iff hm).mpr fun i j => ?_, by linarith⟩
    rw [Real.norm_eq_abs]
    have hij : |hessianMatrix (fun y => u y z.2) z.1 i j| ≤
        ∑ a, ∑ b, |hessianMatrix (fun y => u y z.2) z.1 a b| :=
      (Finset.single_le_sum (f := fun b => |hessianMatrix (fun y => u y z.2) z.1 i b|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ _)).trans (Finset.single_le_sum
          (f := fun a => ∑ b, |hessianMatrix (fun y => u y z.2) z.1 a b|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ _))
    linarith) hh
  have hj : JetControl K β D S u c := hD (fun z hz => hsol.smooth z (hsU hz))
    (fun z hz => hsol.range z (hsU hz))
    (fun z hz w hw => hcl _ (hsU hz).2 _ (hsU hw).2) hb'
  have hr' : 0 + r/2 + r/2 ≤ r := by linarith
  exact h hr' ⟨fun z hz => hsol.smooth z (hsU (hsV hz)),
    fun z hz => hsol.range z (hsU (hsV hz)),
    fun z hz => hsol.equation z (hsU (hsV hz))⟩ (hj.mono hsV)

end ChristoffelMinkowski.SpatialSchauder
end
