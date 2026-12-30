import Orlicz.ChristoffelInverse
import Orlicz.ChristoffelWeights

/-! # The matrix inequality at the maximum of the inverse form divided by h -/

noncomputable section

open Set Filter Topology
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open ParabolicCurvature ParabolicCurvature.Analysis ParabolicCurvature.Evolution

namespace Orlicz.Christoffel

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000

variable {n : ℕ} {F : (Fin n → ℝ) → ℝ}

open Spherical.Newton Homotopy GuanMa GuanMa.Parallel Pinching
namespace InverseForm
variable (u : Directions n) (B : WeakLimit.Support (Ambient n) n)
    (i a : Fin n) {m : ℝ}

theorem diagonal_support (G : (Fin n → ℝ) → ℝ) (A : Assumption31i G)
    (hc : ConcaveOn ℝ (gammaPlus n) G) (hs : B.Strict) (s : ℝ) :
    G (B.radii (point B u i s))⁻¹ ≤
      ∑ j, partialCurvature G (B.radii u)⁻¹ j * (along u B i)⁻¹ s j j := by
  obtain ⟨M,hM,he⟩ := inverse_diagonal u B i hs s
  simp only [Pi.inv_apply,he]
  have hp := gammaPlus_inv (show B.radii (point B u i s) ∈ gammaPlus n from hs _)
  apply (spectral_doubly A.symmetric hc hp hM).trans
  apply tangent_inequality A hc (gammaPlus_inv (hs u))
  intro j
  have hw := mem_doublyStochastic_iff_sum.mp hM
  have : ∃ l, 0 < M j l := by
    by_contra! h
    have hh := Finset.sum_nonpos (s:=Finset.univ) fun l _ => h l
    rw [hw.2.1 j] at hh
    exact one_pos.not_ge hh
  obtain ⟨l,hl⟩ := this
  exact Finset.sum_pos' (fun a _ => mul_nonneg (hw.1 j a) (hp a).le)
    ⟨l,Finset.mem_univ _,mul_pos hl (hp _)⟩

/-- An upper support for the reciprocal of F in a principal direction.
The second derivative includes the diffusion term in [38, Lemma 2.7]. -/
theorem reciprocal_support (H : Assumption51 F) (hs : B.Strict)
    (hm : ∀ v j, (B.s v.val * B.radii v j)⁻¹ ≤ m)
    (he : m = (B.s u.val * B.radii u i)⁻¹) :
    ∃ (D : ℝ → ℝ) (v d : ℝ), Jet D 1 v d ∧ d ≤ B.radii u i / B.s u.val - 1 ∧
      ∀ s, F (B.radii u) / F (B.radii (point B u i s)) ≤ D s := by
  have hn := Nat.zero_lt_of_lt i.isLt
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  let G := dual F
  have A := H.dual_structure hn
  let x := (B.radii u)⁻¹
  have hx : x ∈ gammaPlus n := gammaPlus_inv (hs u)
  have hg : 0 < G x := A.positive _ hx
  let w := partialCurvature G x
  have hw (j) : 0 < w j := A.elliptic _ hx j
  have heuler : ∑ j, w j * x j = G x := A.euler hx
  have hc := Inverse.inv_smooth (along_smooth u B i) (Inverse.det_ne (hs u) (along_zero u B i))
  have hd := Jet.sum fun j => Jet.scale (w j) (jet_of_smooth (hc j j))
  have hv := hd.scale (G x)⁻¹
  simp only [Inverse.inv_zero (hs u) (along_zero u B i),Matrix.diagonal_apply_eq] at hv
  change Jet _ ((G x)⁻¹ * ∑ j, w j * x j) _ _ at hv
  rw [heuler,inv_mul_cancel₀ hg.ne'] at hv
  refine ⟨_,_,_,hv,?_,?_⟩
  · rw [inv_mul_le_iff₀ hg]
    conv_rhs => rw [← heuler,Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [mul_assoc,mul_comm (x j)]
    exact mul_le_mul_of_nonneg_left (inverse_contraction u B i j hs hm he) (hw j).le
  intro s
  have h := diagonal_support u B i G A H.dual_concave hs s
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (inv_pos.mpr hg).le)
  simp only [G,dual,inverseCurvature,x,Pi.inv_apply,inv_inv,mul_inv]
  field_simp
  exact le_rfl

end InverseForm
end Orlicz.Christoffel
