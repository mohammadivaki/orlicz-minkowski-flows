import Orlicz.ChristoffelCurvature

/-! # The uniform estimates of Steps 4–5 -/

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

open GuanMa.Parallel InverseForm

theorem curvature_control (hn : 0 < n) (E : Speed k p f F P) (H : Assumption51 F)
    (hf : PositiveSmooth f) (hp : (k:ℝ)+1 < p) (hk : 0 < k)
    (hroot : SphericalTest f (p+k-1) 1) (A : Spheres P a b) :
    CurvatureControl P (rootDomain n) a := by
  obtain ⟨_,L,_,hL,hcontrol⟩ := function_bounds E H hf hk hp A
  obtain ⟨ε,hε,hc⟩ := uniform_spherical_test hf hroot
  have ha := A.inner
  have hb := ha.trans A.order
  let c := min (a^2) (a^2*ε)
  have hc' : 0 < c := by unfold c; positivity
  have hd := div_pos hc' hb
  obtain ⟨D,hD,hbound⟩ := largest_radius H hd hL
  refine ⟨c/b,D,hd,hD,?_⟩
  intro T hT u hu S t ht x
  have ht' := Ico_subset_Icc_self ht
  obtain ⟨B,hB,hs⟩ := support_model (S.smooth ht') (fun z => (S.eqn _ ht' z).1.2)
  have hr : Radii (data (u t) x.val) (B.radii x) := hB ▸ data_radii B hs x
  have hw : B.s x.val ≤ b := by rw [hB]; exact (support_bounds E A S hu ht' x).1.2
  have h2 : 2 ≤ p := by linarith [show (1:ℝ) ≤ k by exact_mod_cast hk]
  have hl (i) : c/b ≤ B.radii x i := by
    have H₁ := inverse_bound x hn E H hf h2 hk hc hε A S hu ht
      (v:=axis B x i) (Newton.perpendicular B x i)
    rw [actual_axis x B i hB] at H₁
    have h' := (inv_le_inv₀ (mul_pos (B.positive x) (hs x i)) hc').mp H₁
    rw [div_le_iff₀ hb,mul_comm]
    exact h'.trans (mul_le_mul_of_nonneg_right hw (hs _ _).le)
  exact ⟨_,hr,fun i => ⟨hl i,hbound _ hl (hcontrol T hT u hu S t ht x _ hr).2 i⟩⟩

end Orlicz.Christoffel
