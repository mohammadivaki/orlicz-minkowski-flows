import Orlicz.ChristoffelPolar

/-! # Smoothness and ellipticity of the polar support equation -/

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

open Short (projection Endomorphism)
open Polar
namespace PolarFlow
variable {z : Point n}
set_option maxHeartbeats 450000
set_option pp.maxSteps 3000

def speed (F : (Fin n → ℝ) → ℝ) (k : ℕ) (p : ℝ) (f : Ambient n → ℝ)
    (z : Point n) : ℝ :=
  z.1.2.1 - z.1.2.1 * f (x z) * h z ^ (1-p) *
    ((n:ℝ) * evalShape (inverseCurvature (normalized F)) (shape z))⁻¹ ^ k

theorem inverse_pos (hF : Assumption31i F) (hz : z ∈ rootDomain n) :
    0 < evalShape (inverseCurvature F) (shape z) :=
  hF.inverse_positive (eigen_frame (shape_mem hz)).1

theorem smooth (hn : 0 < n) (H : Assumption51 F) (hf : PositiveSmooth f)
    (k : ℕ) (p : ℝ) : ContDiffOn ℝ ∞ (speed F k p f) (rootDomain n) := by
  intro z hz
  obtain ⟨hu,hx,hh⟩ := shape_smooth hz
  have hs : ContDiffAt ℝ ∞ (fun w : Point n => w.1.2.1) z := by fun_prop
  have hfx : ContDiffAt ℝ ∞ f (x z) := hf.smooth ⟨x z,angle_unit (position_ne_zero hz.1 hz.2.1)⟩
  have A := structure_normalized H hn
  have hv := (inverse_regular A (shape_mem hz)).1.comp z hu
  have ht := mul_pos (show 0 < (n:ℝ) from Nat.cast_pos.mpr hn) (inverse_pos A hz)
  exact (hs.sub (((hs.mul (hfx.comp z hx)).mul (hh.rpow_const_of_ne (h_pos hz).ne')).mul
    (((contDiffAt_const.mul hv).inv ht.ne').pow k))).contDiffWithinAt

theorem form_line (x y : Ambient n) (s H : ℝ) (A : Endomorphism n)
    (v : Ambient n) (hv : ⟪y,v⟫ = 0) (t : ℝ) :
    formMap x y s H (A + t • (innerSL ℝ v).smulRight v) =
      formMap x y s H A + (s*H*t) •
        (innerSL ℝ (projection x v)).smulRight (projection x v) := by
  have he : projection y v = v := by
    rw [Short.projection_apply,Newton.project,hv,zero_smul,sub_zero]
  ext w : 1
  simp only [formMap,smul_apply,ContinuousLinearMap.comp_apply,add_apply,
    map_add,map_smul,ContinuousLinearMap.smulRight_apply,innerSL_apply_apply,projection_inner,he]
  module

theorem increment_data (z : Point n) (v : Ambient n) (t : ℝ) :
    z + t • increment v v =
      ((z.1.1,z.1.2.1,z.1.2.2 + t • (innerSL ℝ v).smulRight v),z.2) := by
  rcases z with ⟨⟨y,r,B⟩,q⟩
  simp [increment,Prod.mk_add_mk]

theorem shape_line (z : Point n) {v : Ambient n} (hv : ⟪unitNormal z,v⟫ = 0) (t : ℝ) :
    let l := projection (x z) v
    shape ((z.1.1,z.1.2.1,z.1.2.2 + t • (innerSL ℝ v).smulRight v),z.2) =
      shape z + (z.1.2.1 * h z * t) • increment l l := by
  dsimp only
  rw [increment_data]
  exact congrArg (fun A => (((x z,1,A),0):Point n))
    (form_line (x z) (unitNormal z) z.1.2.1 (h z) z.1.2.2 v hv t)

theorem parabolic (hn : 0 < n) (H : Assumption51 F) (hf : PositiveSmooth f)
    (hk : 0 < k) (p : ℝ) : Parabolic (speed F k p f) (rootDomain n) := by
  intro z hz v hv
  have A := structure_normalized H hn
  have hY := (tangent_iff hz v.val).mpr hv
  let l := projection (x z) v.val
  let c := z.1.2.1 * h z
  let w := z.1.2.1 * f (x z) * h z ^ (1-p)
  let G := evalShape (inverseCurvature (normalized F))
  have hl : l ≠ 0 := oblique_nonzero (xy_pos hz)
    (norm_ne_zero_iff.mp ((unit_norm v).trans_ne one_ne_zero)) hY
  have ht : ⟪x z,l⟫ = 0 := Newton.project_normal (x_norm hz) _
  have hx : 0 < f (x z) := hf.positive ⟨x z,angle_unit (position_ne_zero hz.1 hz.2.1)⟩
  have hw : 0 < w := mul_pos (mul_pos hz.2.1 hx) (Real.rpow_pos_of_pos (h_pos hz) _)
  have hc : 0 < c := mul_pos hz.2.1 (h_pos hz)
  have hG : 0 < G (shape z) := inverse_pos A hz
  obtain ⟨hs,hp⟩ := inverse_regular A (shape_mem hz)
  have hg := derivative_increment
    (((smooth hn H hf k p).contDiffAt ((rootDomain_open n).mem_nhds hz)).differentiableAt
      (by simp)) (increment v.val v.val)
  have he : (fun t : ℝ => speed F k p f (z + t • increment v.val v.val)) =
      (fun t => z.1.2.1 - w * ((n:ℝ) * G (shape z + (c*t) • increment l l))⁻¹ ^ k) := by
    funext t
    rw [increment_data,speed,shape_line z hY]
    rfl
  rw [he] at hg
  have ha := derivative_increment (hs.differentiableAt (by simp)) (increment l l)
  have hd := ha.comp_of_eq 0 ((hasDerivAt_id' (0:ℝ)).const_mul c) (by simp)
  have hd' := hd.const_mul (n:ℝ)
  simp only [Function.comp_def,mul_one] at hd'
  have he0 : shape z + (0:ℝ) • increment l l = shape z := by
    rw [increment_data,zero_smul,add_zero]
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hi := hd'.fun_inv (by simp only [mul_zero,he0]; exact (mul_pos hn' hG).ne')
  have hh := (((hi.pow k).const_mul w).const_sub z.1.2.1)
  have hj := hg.unique hh
  have hq := hp l hl ht
  change 0 < fderiv ℝ (speed F k p f) z (increment v.val v.val)
  rw [hj]
  simp only [mul_zero,he0]
  change 0 < -(w * (k * ((n:ℝ)*G (shape z))⁻¹ ^ (k-1) *
    (-(n * (fderiv ℝ G (shape z) (increment l l) * c)) / (n * G (shape z))^2)))
  have ht' : 0 < fderiv ℝ G (shape z) (increment l l) := hq
  rw [neg_div, mul_neg, mul_neg,neg_neg]
  positivity

end PolarFlow

end Orlicz.Christoffel
