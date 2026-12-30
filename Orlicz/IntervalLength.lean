import Orlicz.Length

/-! # The length estimate on an interval

The gradient inequality is required only on the given interval.
The bound at the right endpoint will allow us to control the motion
until it leaves a neighborhood of a stationary hypersurface.
-/

noncomputable section
open Set

namespace Orlicz

theorem length_interval {p q E D V G : ℝ → ℝ} {e c C θ B x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y)
    (hd : ∀ x ∈ Ici (0:ℝ), HasDerivWithinAt E (D x) (Ici 0) x)
    (hd₀ : ∀ x ∈ Ici (0:ℝ), 0 ≤ D x)
    (hq : ∀ x ∈ Ici (0:ℝ), HasDerivWithinAt p (q x) (Ici 0) x)
    (hc : 0 < c) (hC : 0 < C) (hθ : 0 < θ) (hB : 0 ≤ B)
    (hang : ∀ x ∈ Ici (0:ℝ), c * G x * V x ≤ D x)
    (hb : ∀ x ∈ Ici (0:ℝ), |q x| ≤ B * V x) (hv : ∀ x ∈ Ici (0:ℝ), 0 ≤ V x)
    (he : ∀ t ∈ Ici (0:ℝ), E t < e)
    (hls : ∀ t ∈ Icc x y, (e - E t) ^ (1-θ) ≤ C * G t) :
    p x - B*C/(θ*c) * (e - E x)^θ ≤ p y := by
  let m := B * C / (θ*c)
  let F := fun t => (e - E t)^θ
  have hsub : Icc x y ⊆ Ici 0 := fun _ h => hx.trans h.1
  have hy : y ∈ Ici (0:ℝ) := hx.trans hxy
  have hm := Path.monotone (convex_Ici _) hd hd₀
  have hf (z) (hz : z ∈ Icc x y) : 0 < e - E z :=
    sub_pos.mpr ((hm (hsub hz) hy hz.2).trans_lt (he y hy))
  have hm' : MonotoneOn (fun z => p z - m * F z) (Icc x y) := by
    have hd' (z) (hz : z ∈ Icc x y) := ((hq z (hsub hz)).sub
      ((((hd z (hsub hz)).const_sub e).rpow_const (p := θ)
        (Or.inl (hf z hz).ne')).const_mul m)).mono hsub
    apply Path.monotone (convex_Icc _ _) hd'
    intro z hz
    have H := hsub hz
    let r := (e - E z)^(1-θ)
    have hr : 0 < r := Real.rpow_pos_of_pos (hf z hz) _
    have h₁ : r * V z * c ≤ C * D z := by
      calc
        _ ≤ C * G z * V z * c := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hls z hz) (hv z H)) hc.le
        _ = C * (c * G z * V z) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hang z H) hC.le
    have h₂ : |q z| * (r*c) ≤ B*C*D z := by
      apply (mul_le_mul_of_nonneg_right (hb z H) (mul_nonneg hr.le hc.le)).trans
      linarith only [mul_le_mul_of_nonneg_left h₁ hB]
    have h₃ : (e-E z)^(θ-1) = r⁻¹ := by
      rw [show θ-1 = -(1-θ) by ring,Real.rpow_neg (hf z hz).le]
    have h₄ : m * (-D z * θ * (e-E z)^(θ-1)) = -(B*C*D z/(r*c)) := by
      rw [h₃]
      unfold m
      field_simp
    rw [h₄,sub_neg_eq_add]
    exact neg_le_iff_add_nonneg'.mp ((neg_le_abs _).trans ((le_div_iff₀ (mul_pos hr hc)).mpr h₂))
  have hm₀ : 0 ≤ m := div_nonneg (mul_nonneg hB hC.le) (mul_pos hθ hc).le
  have hF : 0 ≤ F y := Real.rpow_nonneg (hf y (right_mem_Icc.mpr hxy)).le _
  exact (hm' (left_mem_Icc.mpr hxy) (right_mem_Icc.mpr hxy) hxy).trans
    (sub_le_self _ (mul_nonneg hm₀ hF))

end Orlicz
