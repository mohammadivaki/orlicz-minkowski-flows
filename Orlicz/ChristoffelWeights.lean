import Orlicz.ChristoffelSpeed

/-! # The tangent inequality from inverse concavity

The weights of the tangent plane sum to one after normalization by the
reciprocal speed. The scalar estimate is the weighted arithmetic-geometric
mean inequality for the three factors in f.
-/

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

theorem tangent_inequality (A : Assumption31i F) (hc : ConcaveOn ℝ (gammaPlus n) F)
    {x y : Fin n → ℝ} (hx : x ∈ gammaPlus n) (hy : y ∈ gammaPlus n) :
    F y ≤ ∑ i, partialCurvature F x i * y i := by
  have hd : HasDerivAt (fun t : ℝ => x + t • (y-x)) (y-x) 0 := by
    simpa only [one_smul] using! (((hasDerivAt_id' (0:ℝ)).smul_const (y-x)).const_add x)
  have he := ((A.smooth _ hx).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
    _ hd (by simp)
  have hl : F y - F x ≤ fderiv ℝ F x (y-x) := by
    apply ge_of_tendsto he.tendsto_slope_zero_right
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
    simp only [Function.comp_apply,zero_smul,add_zero,zero_add,smul_eq_mul,inv_mul_eq_div]
    rw [le_div_iff₀ ht.1]
    have hm := hc.2 hx hy (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    rw [show (1-t) • x + t • y = x + t • (y-x) by module] at hm
    simp only [smul_eq_mul] at hm
    linarith
  rw [map_sub,derivative_partial_sum,derivative_partial_sum,A.euler hx] at hl
  linarith only [hl]

theorem Assumption51.dual_concave (H : Assumption51 F) :
    ConcaveOn ℝ (gammaPlus n) (dual F) :=
  H.inverse_concave.smul (Nat.cast_nonneg (α:=ℝ) n)

/-- Equivalently, the second derivative of the positive speed divided
by its value is bounded below by the linear combination of derivatives
obtained by taking the second variation here. -/
theorem weight_inequality {x y z : ℝ} (hp : 2 ≤ p) (hk : 0 < k)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    let q := p + (k:ℝ) - 1
    q * (x * y^(p-2) * z^k) ^ (1/q) ≤ x + (p-2)*y + k*z := by
  let q := p + (k:ℝ) - 1
  have hk' : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have hq : 0 < q := by unfold q; linarith
  have h := Real.geom_mean_le_arith_mean3_weighted (div_pos one_pos hq).le
    (div_nonneg (sub_nonneg.mpr hp) hq.le) (div_pos hk' hq).le hx.le hy.le hz.le
    (by field_simp; unfold q; ring)
  dsimp only
  rw [Real.mul_rpow (mul_pos hx (Real.rpow_pos_of_pos hy _)).le (pow_pos hz k).le,
    Real.mul_rpow hx.le (Real.rpow_pos_of_pos hy _).le,← Real.rpow_mul hy.le,
    ← Real.rpow_natCast_mul hz.le,show (p-2)*(1/(p+k-1)) = (p-2)/q by unfold q; ring,
    show (k:ℝ)*(1/(p+k-1)) = k/q by unfold q; ring]
  exact (mul_le_mul_of_nonneg_left h hq.le).trans_eq (by field_simp)

/-- Linear lower support for the speed along a great circle. -/
theorem weight_support {x y z X Y Z D : ℝ} (hp : 2 ≤ p) (hk : 0 < k)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z)
    (hD : Z / z ≤ D) :
    let q := p + (k:ℝ) - 1
    q / X^(1/q) * x^(1/q) ≤
      (X * Y^(2-p) * Z^k)⁻¹ * (x * y^(2-p) * z^k) + (p-2)/Y * y + k*D := by
  have hV := mul_pos (mul_pos hx (Real.rpow_pos_of_pos hy (2-p))) (pow_pos hz k)
  have hV' := mul_pos (mul_pos hX (Real.rpow_pos_of_pos hY (2-p))) (pow_pos hZ k)
  have h := weight_inequality hp hk (div_pos hV hV') (div_pos hy hY) (div_pos hZ hz)
  have he : x * y^(2-p) * z^k / (X * Y^(2-p) * Z^k) * (y/Y)^(p-2) * (Z/z)^k = x/X := by
    rw [Real.div_rpow hy.le hY.le,div_pow,show (2:ℝ)-p = -(p-2) by ring,
      Real.rpow_neg hy.le,Real.rpow_neg hY.le]
    have h₁ := Real.rpow_pos_of_pos hy (p-2)
    have h₂ := Real.rpow_pos_of_pos hY (p-2)
    field_simp
  dsimp only at h ⊢
  rw [he,Real.div_rpow hx.le hX.le] at h
  have h' := mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg (α:=ℝ) k)
  simp only [div_eq_mul_inv] at h h' ⊢
  linarith only [h,h']

end Orlicz.Christoffel
