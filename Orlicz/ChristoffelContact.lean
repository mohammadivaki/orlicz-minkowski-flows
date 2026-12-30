import Orlicz.ChristoffelTangent

/-! # The speed in the principal direction at a maximum of r¹¹/h -/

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

open Spherical.Newton Homotopy GuanMa GuanMa.Parallel Pinching
namespace InverseForm
variable (x : Directions n) (B : WeakLimit.Support (Ambient n) n)
    (i : Fin n) {m ε : ℝ}

theorem axis_jet {v : Ambient n → ℝ} (hv : Newton.Smooth v) :
    ∃ d : ℝ, Jet (fun s => v (point B x i s).val) (v x.val) d
      (Newton.component B v x i - v x.val) := by
  obtain ⟨d,h,h'⟩ := component_radius B hv x i
  exact ⟨d 0,by simp,d,rfl,h,h'⟩

theorem root_jet (hf : PositiveSmooth f) {q : ℝ} :
    ∃ d : ℝ, Jet (fun s => f (point B x i s).val ^ (1/q)) (f x.val ^ (1/q)) d
      ((normalTest f q 1 (x,axis B x i)-1) * (f x.val ^ (1/q))) := by
  have he := normalPower_smooth hf q x
  have hz : fderiv ℝ (normalPower f q) x.val x.val = 0 := by
    have hu := (hasDerivAt_id' (1:ℝ)).smul_const x.val
    rw [one_smul] at hu
    have ht := (he.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 1
      hu (one_smul _ _).symm
    apply ht.unique ((hasDerivAt_const _ (normalPower f q x.val)).congr_of_eventuallyEq _)
    filter_upwards [eventually_gt_nhds one_pos] with t hp
    simp only [Function.comp_apply,normalPower,angular,angle_smul x hp]
    simp [angle]
  obtain ⟨d,h⟩ := axis_jet x B i (normalPower_smooth hf q)
  simp only [Newton.component,hess_apply,OrthonormalBasis.inner_eq_ite,ite_true,hz,
    zero_mul,sub_zero,add_sub_cancel_right,normalPower_val] at h
  refine ⟨d,?_⟩
  simp only [normalTest,normalPower_val,add_sub_cancel_left,div_mul_cancel₀ _
    (Real.rpow_pos_of_pos (hf.positive x) (1/q)).ne']
  exact h

theorem at_maximum (H : Assumption51 F) (hf : PositiveSmooth f)
    (hp : 2 ≤ p) (hk : 0 < k) (hs : B.Strict)
    (hm : ∀ v j, (B.s v.val * B.radii v j)⁻¹ ≤ m)
    (he : m = (B.s x.val * B.radii x i)⁻¹)
    (hc : ε ≤ normalTest f (p+k-1) 1 (x,axis B x i))
    {V : Ambient n → ℝ} (hv : Newton.Smooth V)
    (hw : ∀ y : Directions n, V y.val + B.s y.val =
      f y.val * B.s y.val ^ (2-p) * F (B.radii y) ^ k) :
    let q := p + (k:ℝ) - 1
    let W := V x.val + B.s x.val
    q * ε - (q-1) * (B.radii x i / B.s x.val) ≤
      (Newton.component B V x i + B.radii x i) / W := by
  let q := p + (k:ℝ) - 1
  let W := V x.val + B.s x.val
  let g := f x.val ^ (1/q)
  have hq : 0 < q := by unfold q; linarith [Nat.cast_nonneg (α:=ℝ) k]
  have hg : 0 < g := Real.rpow_pos_of_pos (hf.positive x) _
  have h := B.positive x
  have hW : 0 < W := by
    unfold W
    rw [hw x]
    exact mul_pos (mul_pos (hf.positive x) (Real.rpow_pos_of_pos h _))
      (pow_pos (H.positive _ (hs x)) k)
  obtain ⟨D,d₁,d₂,hD,hd,hD'⟩ := reciprocal_support x B i H hs hm he
  obtain ⟨v,hv'⟩ := axis_jet x B i hv
  obtain ⟨w,hs'⟩ := axis_jet x B i B.smooth
  rw [at_axis] at hs'
  obtain ⟨z,hg'⟩ := root_jet x B i hf (q:=q)
  have hJ := ((((hv'.add hs').scale W⁻¹).add (hs'.scale ((p-2)/B.s x.val))).add
    (hD.scale k)).sub (hg'.scale (q/g))
  have hz : W⁻¹ * (V x.val + B.s x.val) + (p-2)/B.s x.val * B.s x.val + (k:ℝ)*1 -
      q/g * (f x.val ^ (1/q)) = 0 := by
    rw [show V x.val + B.s x.val = W from rfl,inv_mul_cancel₀ hW.ne',
      div_mul_cancel₀ _ h.ne',show f x.val ^ (1/q) = g from rfl,div_mul_cancel₀ _ hg.ne']
    unfold q
    ring
  rw [hz] at hJ
  have ht := hJ.minimum (fun s => sub_nonneg.mpr (by
    let y := point B x i s
    have h' := weight_support hp hk (hf.positive y) (B.positive y) (H.positive _ (hs y))
      (hf.positive x) h (H.positive _ (hs x)) (hD' s)
    rw [← hw x,← hw y] at h'
    exact h'))
  have h₂ := ht.2
  change 0 ≤ W⁻¹ * ((Newton.component B V x i - V x.val) + (B.radii x i - B.s x.val))
    + (p-2)/B.s x.val * (B.radii x i - B.s x.val) + (k:ℝ)*d₂ -
      q/g * ((normalTest f q 1 (x,axis B x i)-1) * g) at h₂
  rw [show q/g * ((normalTest f q 1 (x,axis B x i)-1) * g) =
      q * (normalTest f q 1 (x,axis B x i)-1) by field_simp,
    show (p-2)/B.s x.val * (B.radii x i - B.s x.val) = (p-2)*(B.radii x i/B.s x.val-1)
      by field_simp,
    show W⁻¹ * ((Newton.component B V x i - V x.val) + (B.radii x i - B.s x.val)) =
      (Newton.component B V x i+B.radii x i)/W-1 by
        rw [show (Newton.component B V x i - V x.val) + (B.radii x i - B.s x.val) =
          Newton.component B V x i + B.radii x i - W by unfold W; ring]
        field_simp] at h₂
  change q * ε - (q-1) * (B.radii x i / B.s x.val) ≤
      (Newton.component B V x i + B.radii x i) / W
  have h₃ := mul_le_mul_of_nonneg_left hc hq.le
  have h₄ := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α:=ℝ) k)
  unfold q at h₂ h₃ ⊢
  linarith only [h₂,h₃,h₄]

end InverseForm
end Orlicz.Christoffel
