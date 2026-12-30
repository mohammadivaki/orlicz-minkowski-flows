import Orlicz.ChristoffelDualOperator
import ParabolicCurvature.DualFiber

/-! # Concavity of the polar support equation in the Hessian -/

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
set_option maxHeartbeats 400000
set_option pp.maxSteps 3000


theorem inv_power {X Y Z : ℝ} (hk : 0 < k) (hx : 0 < X) (hy : 0 < Y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1) (hz : a*X+b*Y ≤ Z) :
    Z⁻¹ ^ k ≤ a * X⁻¹ ^ k + b * Y⁻¹ ^ k := by
  have hm : 0 < a*X+b*Y := by
    rcases ha.eq_or_lt with h|h
    · rw [← h,zero_mul,zero_add]
      exact mul_pos (by linarith) hy
    exact add_pos_of_pos_of_nonneg (mul_pos h hx) (mul_nonneg hb hy.le)
  have he : (a*X+b*Y)⁻¹ ≤ a*X⁻¹+b*Y⁻¹ := by
    rw [inv_le_iff_one_le_mul₀ hm]
    calc
      1 = (a+b)^2 := by rw [hab,one_pow]
      _ ≤ _ := by
        field_simp
        nlinarith only [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (X-Y))]
  have hh := pow_le_pow_left₀ (inv_nonneg.mpr (hm.le.trans hz))
    ((inv_anti₀ hm hz).trans he) k
  refine hh.trans ?_
  have hp := (convexOn_rpow (p:=(k:ℝ)) (by exact_mod_cast hk)).2
    (show X⁻¹ ∈ Ici (0:ℝ) from (inv_pos.mpr hx).le)
    (show Y⁻¹ ∈ Ici (0:ℝ) from (inv_pos.mpr hy).le) ha hb hab
  simpa only [smul_eq_mul,Real.rpow_natCast] using hp

theorem affine (x y : Ambient n) (s H : ℝ) (A B : Endomorphism n)
    (a b : ℝ) : formMap x y s H (a • A + b • B) =
      a • formMap x y s H A + b • formMap x y s H B := by
  ext v : 1
  simp only [formMap,smul_apply,ContinuousLinearMap.comp_apply,add_apply,
    map_add,map_smul]
  module

theorem affine_value (s c X Y Z : ℝ) (hc : 0 < c) (hab : a+b = 1)
    (hp : Z ≤ a*X+b*Y) :
    a * (s - c * X) + b * (s - c * Y) ≤ s - c * Z := by
  linear_combination mul_le_mul_of_nonneg_left hp hc.le + s * hab

def fixed (x y : Ambient n) (s H : ℝ) (A : Endomorphism n) : Point n :=
  ((x,1,formMap x y s H A),0)

theorem fixed_concavity (hn : 0 < n) (H : Assumption51 F)
    (x y : Ambient n) (s h : ℝ) :
    ConcaveOn ℝ {A | fixed x y s h A ∈ rootDomain n}
    (fun A => (n:ℝ) * evalShape (inverseCurvature (normalized F)) (fixed x y s h A)) := by
  have hh := response_concave (structure_normalized H hn) (concave_normalized H)
    (fixed x y s h) x n 0 True (fun _ => Nat.cast_pos.mpr hn)
    (fun _ => rfl) (fun _ => rfl) (affine x y s h)
  simpa only [true_and,sub_zero] using hh

theorem compose_concave {K D : Set (Endomorphism n)} {g : Endomorphism n → ℝ}
    (s c : ℝ) (hc : K.Nonempty → 0 < c) (hk : 0 < k)
    (hK : Convex ℝ K) (hD : K ⊆ D) (hg : ConcaveOn ℝ D g)
    (hpos : ∀ A ∈ K, 0 < g A) :
    ConcaveOn ℝ K (fun A => s - c * (g A)⁻¹ ^ k) := by
  refine ⟨hK,?_⟩
  intro A hA B hB a b ha hb hab
  have hp := inv_power (X:=g A) (Y:=g B) (Z:=g (a • A + b • B)) hk
    (hpos A hA) (hpos B hB) ha hb hab
    (hg.2 (hD hA) (hD hB) ha hb hab)
  exact affine_value s c _ _ _ (hc ⟨A,hA⟩) hab hp

theorem concave (hn : 0 < n) (H : Assumption51 F) (hf : PositiveSmooth f)
    (hk : 0 < k) (p : ℝ) : Analysis.Concave (speed F k p f) (rootDomain n) := by
  intro y s w
  let Z (A : Endomorphism n) : Point n := ((y.val,s,A),w)
  let K := {A | Z A ∈ rootDomain n}
  have hc : Convex ℝ K := affine_domain K Z (fun _ _ => rfl) (fun _ _ _ _ _ => rfl)
    (fun _ ha => ha) (fun _ ha _ hb => ⟨ha.1,ha.2.1,hb⟩)
  let z := Z 0
  let c := s * f (x z) * h z ^ (1-p)
  have hw : K.Nonempty → 0 < c := by
    rintro ⟨A,hA⟩
    have hA' : Z A ∈ rootDomain n := hA
    have hq : 0 < f (x (Z A)) :=
      hf.positive ⟨x (Z A),angle_unit (position_ne_zero hA'.1 hA'.2.1)⟩
    exact mul_pos (mul_pos hA'.2.1 hq) (Real.rpow_pos_of_pos (h_pos hA') _)
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hg := fixed_concavity hn H (x z) (unitNormal z) s (h z)
  have H' := compose_concave s c hw hk hc
    (D:={A | fixed (x z) (unitNormal z) s (h z) A ∈ rootDomain n})
    (fun A hA => shape_mem (z:=Z A) hA) hg
    (fun A hA => mul_pos hn' (inverse_pos (structure_normalized H hn) (z:=Z A) hA))
  dsimp only [K,Z,c,z,speed,shape,fixed,h,x,position,unitNormal] at H' ⊢
  exact H'

end PolarFlow

end Orlicz.Christoffel
