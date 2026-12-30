import Orlicz.RegularityLower
import Orlicz.RegularityUpper
import Orlicz.RegularityWeingarten

/-! # Lemma 3.6

We apply the maximum principle to log ‖W‖ − α log h as in [8, Lemma 8].
The notation W in Lean denotes the squared norm. The upper bound on the
determinant and the lower bound on each radius imply the upper bound on
each radius.
-/

noncomputable section
namespace Orlicz.Regularity
open Finset
variable {X : Type} {n : ℕ} {h σ η : X → ℝ} {r : X → Fin n → ℝ} {f : X → ℝ} {ϕ : ℝ → ℝ}

def curvatureTest (h : X → ℝ) (r : X → Fin n → ℝ) (α : ℝ) (x : X) :=
  (1/2 : ℝ) * Real.log (W r x) - α * Real.log (h x)

variable {a b C c d : ℝ}
variable (F : Flow n h σ η r f ϕ)
include F

theorem curvature_evolution (K : Coefficients F.toFrame h η r f ϕ C) (x : X) :
    F.L (curvatureTest h r (C+2)) x ≤
      V h σ f ϕ x * (C + (C+2)*(n-1 : ℝ) / h x - T r x) + (C+3)*η x := by
  have hc : 0 < C := zero_lt_one.trans_le K.one
  have hp := F.ph x
  have hl : V h σ f ϕ x * ((1-n : ℝ)/h x + T r x) - η x ≤
      F.L (fun y => Real.log (h y)) x := by
    rw [F.Llog F.sh F.ph,F.Lh]
    apply le_trans _ (le_add_of_nonneg_right (mul_nonneg (F.pV x).le
      (sum_nonneg fun i _ => mul_nonneg (F.pκ x i).le (sq_nonneg _))))
    apply le_of_eq
    field_simp
  unfold curvatureTest
  rw [F.Lsub (F.mul (F.const _) (F.log F.sW F.pW)) (F.mul (F.const _) (F.log F.sh F.ph)),
    F.Lscale _ (F.log F.sW F.pW), F.Lscale _ (F.log F.sh F.ph)]
  have he := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ C+2)
  simp only [div_eq_mul_inv] at he ⊢
  linarith only [F.L_logW K x,he]

theorem curvature_contact (K : Coefficients F.toFrame h η r f ϕ C)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (x : X) (hh : a ≤ h x) (hη : η x ≤ b) (hσ : c ≤ σ x)
    (hmax : 0 ≤ F.L (curvatureTest h r (C+2)) x) :
    T r x ≤ C + (C+2)*(n-1 : ℝ) / a + (C+3)*b / (C⁻¹*c) := by
  have hC : 0 < C := zero_lt_one.trans_le K.one
  have hn : (1:ℝ) ≤ n := by exact_mod_cast F.hn
  have hp := F.pV x
  have hs : C⁻¹*c ≤ V h σ f ϕ x := mul_le_mul (K.theta x).1 hσ hc.le (F.pθ x).le
  have h₁ := hmax.trans (curvature_evolution F K x)
  have h₂ : T r x - (C+(C+2)*(n-1 : ℝ)/h x) ≤ (C+3)*b / V h σ f ϕ x := by
    apply (le_div_iff₀ hp).mpr
    linarith only [h₁, mul_le_mul_of_nonneg_left hη (by positivity : 0 ≤ C+3)]
  have h₃ := h₂.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hs)
  have h₄ := div_le_div_of_nonneg_left
    (mul_nonneg (by positivity : 0 ≤ C+2) (sub_nonneg.mpr hn)) ha hh
  linarith only [h₃,h₄]

theorem curvature_sq_bound (ha : 0 < a) (hb : 0 < b)
    (hC : ∀ x, h x ∈ Set.Icc a b ∧ η x ∈ Set.Icc a b)
    (hc : 0 < c) (hσ : ∀ x, c ≤ σ x) :
    ∃ B : ℝ, 0 < B ∧ ∀ x, W r x ≤ B := by
  obtain ⟨C,K⟩ := F.compact ha hb hC
  have hC' : 0 < C := zero_lt_one.trans_le K.one
  let α := C+2
  have hα : 0 < α := by unfold α; positivity
  let u := curvatureTest h r α
  have hs : F.smooth u := F.sub (F.mul (F.const _) (F.log F.sW F.pW))
    (F.mul (F.const α) (F.log F.sh F.ph))
  obtain ⟨_,m,hi⟩ := F.initial hs
  let L := C + (C+2)*(n-1 : ℝ) / a + (C+3)*b / (C⁻¹*c)
  let M := max m (1/2 * Real.log (n * L^2) - α*Real.log a)
  refine ⟨Real.exp (2*(M+α*Real.log b)),Real.exp_pos _,fun y => ?_⟩
  obtain ⟨x,hxy,hx⟩ := F.atMax hs y
  have hm : u x ≤ M := by
    rcases hx with hx|hx
    · exact (hi x hx).2.trans (le_max_left _ _)
    have ht : T r x ≤ L :=
      curvature_contact F K ha hb hc x (hC x).1.1 (hC x).2.2 (hσ x) hx.1
    have hu : W r x ≤ n * L^2 := by
      have hk (i : Fin n) : κ r x i ≤ L :=
        (single_le_sum (f:=κ r x) (fun j _ => (F.pκ x j).le) (mem_univ i)).trans ht
      simpa only [W,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
        sum_le_sum (s:=univ) (fun i _ => pow_le_pow_left₀ (F.pκ x i).le (hk i) 2)
    exact (sub_le_sub (mul_le_mul_of_nonneg_left (Real.log_le_log (F.pW x) hu)
      (by norm_num : (0:ℝ) ≤ 1/2)) (mul_le_mul_of_nonneg_left
      (Real.log_le_log ha (hC x).1.1) hα.le)).trans (le_max_right _ _)
  rw [← Real.log_le_iff_le_exp (F.pW y)]
  have hl := hxy.trans hm
  change 1/2 * Real.log (W r y) - α * Real.log (h y) ≤ M at hl
  linarith only [hl,mul_le_mul_of_nonneg_left (Real.log_le_log (F.ph y) (hC y).1.2) hα.le]

theorem radii_bounds (hd : 0 < d) (hu : ∀ x, σ x ≤ d) {B : ℝ}
    (hB : 0 < B) (hw : ∀ x, W r x ≤ B) :
    ∃ l L : ℝ, 0 < l ∧ 0 < L ∧ ∀ x i, r x i ∈ Set.Icc l L := by
  let M := B+1
  have hM : 0 < M := by unfold M; positivity
  have hk (x i) : κ r x i ≤ M := by
    have he : (κ r x i)^2 ≤ W r x := single_le_sum (f:=fun i => (κ r x i)^2)
      (fun _ _ => sq_nonneg _) (mem_univ i)
    unfold M
    linarith only [he, hw x,sq_nonneg (κ r x i - 1/2)]
  refine ⟨M⁻¹,d*M^(n-1),inv_pos.mpr hM, by positivity, fun x i => ⟨?_,?_⟩⟩
  · exact (inv_le_comm₀ hM (F.pr x i)).mpr (hk x i)
  · let S := (univ : Finset (Fin n)).erase i
    have hp : (∏ j ∈ S, κ r x j) ≤ M^(n-1) := by
      have he : S.card = n-1 := by simp [S]
      rw [← he, ← prod_const]
      exact prod_le_prod₀ (fun j _ => (F.pκ x j).le) (fun j _ => hk x j)
    have he : σ x * (∏ j ∈ S, κ r x j) = r x i := by
      rw [F.det, ← prod_erase_mul _ _ (mem_univ i)]
      change (∏ j ∈ S, r x j) * r x i * (∏ j ∈ S, (r x j)⁻¹) = _
      rw [prod_inv_distrib, mul_right_comm, mul_inv_cancel₀ (prod_pos
        (fun j _ => F.pr x j)).ne',one_mul]
    exact he ▸ mul_le_mul (hu x) hp (prod_pos (fun j _ => F.pκ x j)).le hd.le

theorem lemma_3_6 (ha : 0 < a) (hb : 0 < b)
    (hC : ∀ x, h x ∈ Set.Icc a b ∧ η x ∈ Set.Icc a b) :
    ∃ c d : ℝ, 0 < c ∧ 0 < d ∧ ∀ x, σ x ∈ Set.Icc c d ∧
      ∀ i, r x i ∈ Set.Icc c d := by
  obtain ⟨c,hc,hl⟩ := lemma_3_4 F ha hb hC
  obtain ⟨d,hd,hu⟩ := lemma_3_5 F ha hb hC
  obtain ⟨B,hB,hw⟩ := curvature_sq_bound F ha hb hC hc hl
  obtain ⟨l,L,h₁,h₂,hr⟩ := radii_bounds F hd hu hB hw
  refine ⟨min c l, max d L, lt_min hc h₁, hd.trans_le (le_max_left _ _),fun x => ⟨?_,?_⟩⟩
  · exact ⟨(min_le_left _ _).trans (hl x), (hu x).trans (le_max_left _ _)⟩
  · exact fun i => ⟨(min_le_right _ _).trans (hr x i).1, (hr x i).2.trans (le_max_right _ _)⟩

theorem principal_curvatures (ha : 0 < a) (hb : 0 < b)
    (hC : ∀ x, h x ∈ Set.Icc a b ∧ η x ∈ Set.Icc a b) :
    ∃ l L : ℝ, 0 < l ∧ 0 < L ∧ ∀ x i, κ r x i ∈ Set.Icc l L := by
  obtain ⟨c,d,hc,hd,hr⟩ := lemma_3_6 F ha hb hC
  exact ⟨d⁻¹,c⁻¹, inv_pos.mpr hd, inv_pos.mpr hc,fun x i =>
    ⟨inv_anti₀ (F.pr x i) ((hr x).2 i).2,
      (inv_anti₀ hc ((hr x).2 i).1)⟩⟩

end Orlicz.Regularity
