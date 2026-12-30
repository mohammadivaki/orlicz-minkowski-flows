import Orlicz.ChristoffelSpeed
import ParabolicCurvature.DualSupportProjective
import ParabolicCurvature.DualSupportStrict
import ParabolicCurvature.DualElliptic

/-! # The polar support equation in Step 6

The function F need only be inverse concave. We apply the parabolic
estimates in [9] to the support function of the polar body. If y is the
normal of the polar body, then x is the direction of its position vector,
and h is the reciprocal of the length of this vector.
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

open Short (projection Endomorphism)
open Polar
namespace PolarFlow
variable {z : Point n}
set_option maxHeartbeats 1500000

def normalized (F : (Fin n → ℝ) → ℝ) (r : Fin n → ℝ) := (n:ℝ) * F r

theorem structure_normalized (H : Assumption51 F) (hn : 0 < n) :
    Assumption31i (normalized F) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  let G := fun r => (n:ℝ) * F r
  have hG : Assumption31i G := by
    refine ⟨fun _ hr => contDiffAt_const.mul (H.smooth _ hr),
      fun _ hr => mul_pos hn' (H.positive _ hr),?_,?_,?_,?_⟩
    · intro r hr i
      unfold G partialCurvature
      rw [(((H.smooth _ hr).differentiableAt (by simp)).hasFDerivAt.const_mul (n:ℝ)).fderiv]
      exact mul_pos hn' (H.elliptic r hr i)
    · intro r hr t ht
      rw [show G (t • r) = n * F (t • r) by rfl,H.homogeneous r hr t ht,mul_left_comm]
    · simp [G,H.normalized]
    · intro r hr σ
      simp only [G,H.symmetric r hr σ]

  exact hG

theorem concave_normalized (H : Assumption51 F) :
    ConcaveOn ℝ (gammaPlus n) (inverseCurvature (normalized F)) := by
  have he : inverseCurvature (normalized F) =
      fun x => (n:ℝ)⁻¹ * inverseCurvature F x := by
    funext x
    simp [normalized,inverseCurvature,mul_comm]
  rw [he]
  exact H.inverse_concave.smul (inv_nonneg.mpr (Nat.cast_nonneg (α:=ℝ) n))

def x (z : Point n) := angle (position z)
def h (z : Point n) := ‖position z‖⁻¹
def formMap (x y : Ambient n) (s H : ℝ) (A : Endomorphism n) : Endomorphism n :=
  (s * H) • (projection x).comp ((projection y).comp
    (A.comp ((projection y).comp (projection x))))

def shape (z : Point n) : Point n :=
  ((x z,1,formMap (x z) (unitNormal z) z.1.2.1 (h z) z.1.2.2),0)

theorem x_norm (hz : z ∈ rootDomain n) : ‖x z‖ = 1 :=
  unit_norm (⟨_,angle_unit (position_ne_zero hz.1 hz.2.1)⟩:Directions n)

theorem h_pos (hz : z ∈ rootDomain n) : 0 < h z :=
  inv_pos.mpr (norm_pos_iff.mpr (position_ne_zero hz.1 hz.2.1))

theorem xy_pos (hz : z ∈ rootDomain n) : 0 < ⟪x z,unitNormal z⟫ := by
  have hn := norm_pos_iff.mpr hz.1
  have he : ⟪position z,z.1.1⟫ = z.1.2.1 * ‖z.1.1‖^2 := by
    rw [position,inner_add_left,inner_sub_left,real_inner_smul_left,real_inner_smul_left,
      real_inner_smul_left,real_inner_self_eq_norm_sq,real_inner_comm z.1.1 z.2]
    ring
  change 0 < ⟪h z • position z,‖z.1.1‖⁻¹ • z.1.1⟫
  rw [real_inner_smul_left,real_inner_smul_right,he]
  exact mul_pos (h_pos hz) (mul_pos (inv_pos.mpr hn) (mul_pos hz.2.1 (sq_pos_of_pos hn)))

theorem tangent_iff (hz : z ∈ rootDomain n) (v : Ambient n) :
    ⟪unitNormal z,v⟫ = 0 ↔ ⟪z.1.1,v⟫ = 0 := by
  rw [unitNormal,real_inner_smul_left,mul_eq_zero]
  simp [hz.1]

theorem y_norm (hz : z ∈ rootDomain n) : ‖unitNormal z‖ = 1 := by
  simp [unitNormal,norm_smul,hz.1]

theorem shape_mem (hz : z ∈ rootDomain n) : shape z ∈ rootDomain n := by
  refine ⟨norm_ne_zero_iff.mp ((x_norm hz).trans_ne one_ne_zero),one_pos,?_⟩
  intro v hv
  change ⟪x z,v.val⟫ = 0 at hv
  let w := projection (unitNormal z) v.val
  have hw : w ≠ 0 := oblique_nonzero (by rw [real_inner_comm]; exact xy_pos hz)
    (norm_ne_zero_iff.mp ((unit_norm v).trans_ne one_ne_zero)) hv
  have ht : ⟪z.1.1,w⟫ = 0 := (tangent_iff hz w).mp (Newton.project_normal (y_norm hz) _)
  let e : Directions n := ⟨‖w‖⁻¹ • w,by simp [norm_smul,hw]⟩
  have he := hz.2.2 e (by simp [e,real_inner_smul_right,ht])
  simp only [e,map_smul,real_inner_smul_left,real_inner_smul_right] at he
  have hw' : 0 < ⟪w,z.1.2.2 w⟫ :=
    pos_of_mul_pos_right (pos_of_mul_pos_right he (by positivity)) (by positivity)
  have he' : projection (x z) v.val = v.val := by
    rw [Short.projection_apply,Newton.project,hv,zero_smul,sub_zero]
  change 0 < ⟪v.val,(z.1.2.1*h z) • projection (x z)
    (projection (unitNormal z) (z.1.2.2 (projection (unitNormal z) (projection (x z) v.val))))⟫
  rw [real_inner_smul_right,projection_inner,projection_inner,he']
  exact mul_pos (mul_pos hz.2.1 (h_pos hz)) hw'

theorem shape_smooth (hz : z ∈ rootDomain n) :
    ContDiffAt ℝ ∞ shape z ∧ ContDiffAt ℝ ∞ x z ∧ ContDiffAt ℝ ∞ h z := by
  have hn := position_ne_zero hz.1 hz.2.1
  have hy := root_position_smooth hz
  have hx : ContDiffAt ℝ ∞ x z := (angle_smooth hn).comp z hy
  have hh : ContDiffAt ℝ ∞ h z := (hy.norm ℝ hn).inv (norm_ne_zero_iff.mpr hn)
  have hm := proj_smooth hx
  have hl := proj_smooth (normal_smooth hz.1)
  have hA : ContDiffAt ℝ ∞ (fun w : Point n => w.1.2.2) z := by fun_prop
  have hs : ContDiffAt ℝ ∞ (fun w : Point n => w.1.2.1) z := by fun_prop
  refine ⟨?_,hx,hh⟩
  have hu := (hs.mul hh).smul (hm.clm_comp (hl.clm_comp (hA.clm_comp (hl.clm_comp hm))))
  exact (hx.prodMk (contDiffAt_const.prodMk hu)).prodMk contDiffAt_const

end PolarFlow

end Orlicz.Christoffel
