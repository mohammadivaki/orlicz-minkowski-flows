import Orlicz.ChristoffelQuotient

/-! # Bounds for the curvature function and the largest radius -/

noncomputable section

open Set Filter Topology
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open ParabolicCurvature ParabolicCurvature.Analysis ParabolicCurvature.Evolution

namespace Orlicz.Christoffel

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000

variable {n k : ℕ} {a b p t T : ℝ} {F : (Fin n → ℝ) → ℝ}
    {f : Ambient n → ℝ} {P : Point n → ℝ} {u : ℝ → Ambient n → ℝ}

/-- Both bounds are uniform on the interval of smooth existence. -/
def Control (P : Point n → ℝ) (a : ℝ) (F : (Fin n → ℝ) → ℝ) : Prop :=
  ∃ l L : ℝ, 0 < l ∧ 0 < L ∧
  ∀ T : ℝ, 0 < T → ∀ u, u 0 = (fun _ => a) → Analysis.Flow P (rootDomain n) (Icc 0 T) u →
    ∀ t ∈ Ico 0 T, ∀ x : Directions n, ∀ r, Radii (data (u t) x.val) r →
      F r ∈ Icc l L

theorem rate_eq (E : Speed k p f F P)
    (S : Analysis.Flow P (rootDomain n) (Icc 0 T) u)
    (ht : t ∈ Icc 0 T) {x : Directions n} {r : Fin n → ℝ} (hr : Radii (data (u t) x.val) r) :
    quotient P u t x.val + 1 = f x.val * (u t x.val) ^ (1-p) * F r ^ k := by
  have hh : 0 < u t x.val := (S.eqn _ ht x).1.2.1
  rw [quotient_val,E.value _ (S.eqn _ ht x).1 _ hr (unit_norm x)]
  change (f x.val * (u t x.val) ^ (2-p) * F r ^ k - u t x.val) / u t x.val + 1 = _
  rw [show (2:ℝ)-p = 1-p+1 by ring,Real.rpow_add_one hh.ne']
  field_simp
  ring

theorem function_bounds (E : Speed k p f F P) (H : Assumption51 F)
    (hf : PositiveSmooth f) (hk : 0 < k) (hp : (k:ℝ)+1 < p) (B : Spheres P a b) :
    Control P a F := by
  let _ := directions_nonempty n
  obtain ⟨m,M,hm,hM,hi⟩ := initial_quotients E B
  obtain ⟨c,C,hc,hC,hf'⟩ := positive_range hf.continuous hf.positive
  have hb := B.inner.trans B.order
  have ha := B.inner
  let l := c * b ^ (1-p)
  let L := C * a ^ (1-p)
  have hl : 0 < l := mul_pos hc (Real.rpow_pos_of_pos hb _)
  have hL : 0 < L := mul_pos hC (Real.rpow_pos_of_pos ha _)
  refine ⟨min 1 (1/L), max 1 ((M+1)/l),by positivity,by positivity,?_⟩
  intro T _ u hu S t ht x r hr
  have h₀ (y : Directions n) : quotient P u 0 y.val ∈ Icc m M := by
    rw [quotient_val,hu]
    exact hi y
  have hh := (support_bounds E B S hu (Ico_subset_Icc_self ht) x).1
  have hq := upper_quotient E H hp S hM (fun y => (h₀ y).2) ht x
  have hq' := lower_quotient E H hp S hm hM h₀ ht x
  have hs := rate_eq E S (Ico_subset_Icc_self ht) hr
  have hF := H.positive _ hr.1
  have hn : 1-p ≤ 0 := by linarith [Nat.cast_nonneg (α:=ℝ) k]
  have hw : f x.val * u t x.val ^ (1-p) ∈ Icc l L := by
    refine ⟨mul_le_mul (hf' x).1 (Real.rpow_le_rpow_of_nonpos (ha.trans_le hh.1) hh.2 hn)
      (Real.rpow_pos_of_pos hb _).le (hf.positive x).le,?_⟩
    exact mul_le_mul (hf' x).2 (Real.rpow_le_rpow_of_nonpos ha hh.1 hn)
      (Real.rpow_pos_of_pos (ha.trans_le hh.1) _).le hC.le
  constructor
  · rcases le_total 1 (F r) with h|h
    · exact (min_le_left _ _).trans h
    apply (min_le_right _ _).trans
    rw [div_le_iff₀ hL,mul_comm (F r)]
    apply (show 1 ≤ quotient P u t x.val + 1 by linarith only [hq']).trans
    rw [hs]
    exact mul_le_mul hw.2 (pow_le_of_le_one hF.le h hk.ne') (pow_nonneg hF.le _) hL.le
  rcases le_total (F r) 1 with h|h
  · exact h.trans (le_max_left _ _)
  apply le_max_of_le_right
  rw [le_div_iff₀ hl,mul_comm]
  apply le_trans _ (add_le_add_left hq 1)
  rw [hs]
  exact mul_le_mul hw.1 (le_self_pow₀ h hk.ne') hF.le (hl.trans_le hw.1).le

/-- Step 5. Divide by the smallest radius. The reciprocal vector lies
in the unit cube and belongs to a compact positive superlevel set of F_*.
-/
theorem largest_radius (H : Assumption51 F) {d L : ℝ} (hd : 0 < d) (hL : 0 < L) :
    ∃ D : ℝ, 0 < D ∧ ∀ r : Fin n → ℝ, (∀ i, d ≤ r i) → F r ≤ L → ∀ i, r i ≤ D := by
  obtain ⟨K,hK,hΓ,hS⟩ := H.compact_inverse_superlevel (r:=1) (div_pos hd hL)
  obtain ⟨c,_,hc,_,hw⟩ := compact_positive_weights (w:=fun r i => r i)
    hK (fun r hr => hΓ hr) (fun _ _ i => (continuous_apply i).continuousAt)
  refine ⟨L/c,div_pos hL hc,?_⟩
  intro r hr hR i
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ r ⟨i,Finset.mem_univ _⟩
  have h (l) := hj l (Finset.mem_univ _)
  have hpos : r ∈ gammaPlus n := fun l => hd.trans_le (hr l)
  have hm := hpos j
  have hF := H.positive _ hpos
  have hmin : r j ≤ F r := by
    have hh := H.dual_structure (show 0 < n from Nat.zero_lt_of_lt i.isLt)
    have hmono := hh.strictMonoOn.monotoneOn
      (show (fun l => (r l)⁻¹) ∈ gammaPlus n from gammaPlus_inv hpos)
      (show (fun _ => (r j)⁻¹) ∈ gammaPlus n from fun _ => inv_pos.mpr hm)
      (show (fun l => (r l)⁻¹) ≤ fun _ => (r j)⁻¹ from
        fun l => (inv_le_inv₀ (hpos l) hm).mpr (h l))
    simp only [dual,inverseCurvature,inv_inv,H.ball hm] at hmono
    exact (inv_le_inv₀ hF hm).mp
      (le_of_mul_le_mul_left hmono (Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)))
  have hmem : (fun l => r j / r l) ∈ K := by
    apply hS _ (fun l => div_pos hm (hpos l)) (fun l => (div_le_one (hpos l)).mpr (h l))
    have he : (fun l => (r j / r l)⁻¹) = (r j)⁻¹ • r := by
      ext l
      simp [div_eq_mul_inv,mul_comm]
    rw [inverseCurvature,he,H.homogeneous r hpos _ (inv_pos.mpr hm),mul_inv,inv_inv,
      ← div_eq_mul_inv]
    exact div_le_div₀ hm.le (hr j) hF hR
  rw [le_div_iff₀ hc,mul_comm]
  exact ((le_div_iff₀ (hpos i)).mp (hw _ hmem i).1).trans (hmin.trans hR)

end Orlicz.Christoffel
