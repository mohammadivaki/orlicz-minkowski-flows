import ParabolicCurvature.EuclideanTheorems

/-! # The speed of (5.2) in Gauss coordinates

We normalize the curvature function to one. The spectral extension theorem
of [9] uses the normalization n. We apply it to n F_*.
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

/-- Assumption 5.1. A function of the principal radii is symmetric. -/
structure Assumption51 (F : (Fin n → ℝ) → ℝ) : Prop extends Assumption31ii F where
  smooth : ∀ r ∈ gammaPlus n, ContDiffAt ℝ ∞ F r
  positive : ∀ r ∈ gammaPlus n, 0 < F r
  elliptic : ∀ r ∈ gammaPlus n, ∀ i, 0 < partialCurvature F r i
  homogeneous : ∀ r ∈ gammaPlus n, ∀ t : ℝ, 0 < t → F (t • r) = t * F r
  normalized : F (fun _ => 1) = 1
  symmetric : ∀ r ∈ gammaPlus n, ∀ σ : Equiv.Perm (Fin n), F (r ∘ σ) = F r

theorem Assumption51.ball (H : Assumption51 F) (ha : 0 < a) : F (fun _ => a) = a := by
  simpa [Pi.smul_def,H.normalized] using H.homogeneous (fun _ => 1) (fun _ => one_pos) a ha

def dual (F : (Fin n → ℝ) → ℝ) (r : Fin n → ℝ) := (n:ℝ) * inverseCurvature F r

theorem Assumption51.dual_structure (H : Assumption51 F) (hn : 0 < n) :
    Assumption31i (dual F) := by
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
  have he : dual F = fun r => ((n:ℝ) * n) * inverseCurvature G r := by
    ext r
    simp only [dual,inverseCurvature,G,mul_inv]
    field_simp
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro r hr
    rw [he]
    exact contDiffAt_const.mul (hG.inverse_smooth hr)
  · intro r hr
    rw [he]
    exact mul_pos (mul_pos hn' hn') (hG.inverse_positive hr)
  · intro r hr i
    rw [he,partialCurvature,
      (((hG.inverse_smooth hr).differentiableAt (by simp)).hasFDerivAt.const_mul
        ((n:ℝ) * n)).fderiv]
    exact mul_pos (mul_pos hn' hn') (hG.inverse_elliptic hr i)
  · intro r hr t ht
    rw [he]
    simp only [hG.inverse_homogeneous hr ht,mul_left_comm t]
  · simp [dual,inverseCurvature,H.normalized]
  · intro r hr σ
    unfold dual inverseCurvature
    rw [← H.symmetric _ (gammaPlus_inv hr) σ]
    rfl

/-- A smooth elliptic representative of the normal velocity on strict
support jets. The equation on the sphere is independent of the extension. -/
structure Speed (k : ℕ) (p : ℝ) (f : Ambient n → ℝ) (F : (Fin n → ℝ) → ℝ)
    (P : Point n → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ P (rootDomain n)
  elliptic : Parabolic P (rootDomain n)
  value : ∀ z ∈ rootDomain n, ∀ r, Radii z r → ‖z.1.1‖ = 1 →
    P z = f z.1.1 * z.1.2.1 ^ (2-p) * F r ^ k - z.1.2.1

theorem speed_exists (hn : 0 < n) (hk : 0 < k) (p : ℝ)
    (hf : PositiveSmooth f) (H : Assumption51 F) :
    ∃ P, Speed k p f F P := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have h := H.dual_structure hn
  obtain ⟨g,hg⟩ := h.spectral
  let L := SpectralLift.speed g .reciprocal (fun _ => 1)
  have E : ExtendedSpeed .reciprocal (dual F) (fun _ => 1) L (rootDomain n) :=
    hg.extended h .reciprocal (fun _ _ _ _ _ _ => one_pos)
      (fun _ _ _ _ _ _ => contDiffAt_const)
  let A (z : Point n) := (n:ℝ) * (L z + 1)
  let b (z : Point n) := z.1.2.1
  let w (z : Point n) := angular f z.1.1
  let P (z : Point n) := w z * b z ^ (2-p) * A z ^ k - b z
  have hA (z) (hz : z ∈ rootDomain n) : ContDiffAt ℝ ∞ A z :=
    contDiffAt_const.mul ((E.smooth.contDiffAt (E.domain.mem_nhds hz)).add contDiffAt_const)
  have hb (z) : ContDiffAt ℝ ∞ b z := contDiffAt_fst.snd.fst
  have hw (z) (hz : z ∈ rootDomain n) : ContDiffAt ℝ ∞ w z :=
    (show ContDiffAt ℝ ∞ f (angle z.1.1) from hf.smooth ⟨_,angle_unit hz.1⟩).comp z
      ((angle_smooth hz.1).comp (f:=fun z : Point n => z.1.1) z contDiffAt_fst.fst)
  refine ⟨P,fun z hz => ContDiffAt.contDiffWithinAt ?_,?_,?_⟩
  · exact (((hw z hz).mul ((hb z).rpow_const_of_ne hz.2.1.ne')).mul
      ((hA z hz).pow k)).sub (hb z)
  · intro z hz v hv
    let V : Point n := ((0,0,(innerSL ℝ v.val).smulRight v.val),0)
    have hL : 0 < fderiv ℝ L z V := E.spectral.parabolic h E.domain E.smooth z hz v hv
    have dL := ((E.smooth.contDiffAt (E.domain.mem_nhds hz)).differentiableAt
      (by simp)).hasFDerivAt
    have da : 0 < fderiv ℝ A z V := by
      rw [((dL.add_const (1:ℝ)).const_mul (n:ℝ)).fderiv]
      exact mul_pos hn' hL
    have ap : 0 < A z := by
      simp only [A,L,SpectralLift.speed,Law.speed,inv_one,sub_add_cancel]
      exact mul_pos hn' (inv_pos.mpr (hg.jet_positive h hz))
    have db : fderiv ℝ b z V = 0 := by
      erw [(hasFDerivAt_id (𝕜:=ℝ) z).fst.snd.fst.fderiv]
      rfl
    have dw : fderiv ℝ w z V = 0 := by
      have ha := ((show ContDiffAt ℝ ∞ f (angle z.1.1) from hf.smooth ⟨_,angle_unit hz.1⟩).comp z.1.1 (angle_smooth hz.1)).differentiableAt
        (by simp)
      erw [(ha.hasFDerivAt.comp z (hasFDerivAt_id (𝕜:=ℝ) z).fst.fst).fderiv]
      exact map_zero (fderiv ℝ (f ∘ angle) z.1.1)
    have bp : 0 < b z := hz.2.1
    have wp : 0 < w z := hf.positive ⟨_,angle_unit hz.1⟩
    have d := ((((hw z hz).differentiableAt (by simp)).hasFDerivAt.mul
      (((hb z).differentiableAt (by simp)).hasFDerivAt.rpow_const (p:=2-p)
        (Or.inl bp.ne'))).mul (((hA z hz).differentiableAt (by simp)).hasFDerivAt.pow k)).sub
          ((hb z).differentiableAt (by simp)).hasFDerivAt
    change 0 < fderiv ℝ _ z V
    erw [d.fderiv]
    change 0 < w z * b z ^ (2-p) * ((k • A z ^ (k-1)) * fderiv ℝ A z V) +
      A z ^ k * (w z * ((2-p)*b z^(2-p-1) * fderiv ℝ b z V) +
        b z ^ (2-p) * fderiv ℝ w z V) - fderiv ℝ b z V
    simp only [db,dw,mul_zero,add_zero,sub_zero,nsmul_eq_mul]
    positivity
  intro z hz r hr hu
  have he : A z = F r := by
    unfold A
    rw [E.spectral.represents.value z hz r hr,Law.speed]
    simp only [dual,inverseCurvature,inv_inv,inv_one,sub_add_cancel,mul_inv]
    field_simp
  have hw' : w z = f z.1.1 := angular_val f ⟨_,by simp [hu]⟩
  unfold P
  rw [he,hw']

end Orlicz.Christoffel
