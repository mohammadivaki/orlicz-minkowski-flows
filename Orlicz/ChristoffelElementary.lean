import Orlicz.ChristoffelSpeed
import ParabolicCurvature.Structure

/-! # The elementary symmetric function in Assumption 5.1 -/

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


/-- For the normalization in Assumption 5.1 we divide σₖ by the
binomial coefficient before taking the k-th root. -/
theorem elementary (hk : 0 < k) (hkn : k ≤ n) :
    Assumption51 (fun r : Fin n → ℝ => normalizedSigma k r ^ ((k:ℝ)⁻¹)) := by
  obtain ⟨A,B⟩ := normalizedRoot_structure hk hkn
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (hk.trans_le hkn)
  let G := normalizedRoot (n:=n) k
  have h : (fun r : Fin n → ℝ => normalizedSigma k r ^ ((k:ℝ)⁻¹)) =
      (fun r => (n:ℝ)⁻¹ * G r) := by
    funext r
    unfold G normalizedRoot
    rw [inv_mul_cancel_left₀ hn.ne']
  rw [h]
  have hi : inverseCurvature (fun r => (n:ℝ)⁻¹ * G r) =
      fun x => (n:ℝ) * inverseCurvature G x := by
    funext x
    rw [inverseCurvature,mul_inv,inv_inv]
    rfl
  refine ⟨⟨?_,?_⟩,fun r hr => contDiffAt_const.mul (A.smooth r hr),
    fun r hr => mul_pos (inv_pos.mpr hn) (A.positive r hr),?_,?_,?_,?_⟩
  · rw [hi]
    exact B.inverse_concave.smul hn.le
  · intro x hx
    rw [hi]
    simpa using (B.inverse_boundary _ hx).const_mul (n:ℝ)
  · intro r hr i
    unfold partialCurvature
    rw [(((A.smooth _ hr).differentiableAt (by simp)).hasFDerivAt.const_mul
      (n:ℝ)⁻¹).fderiv]
    exact mul_pos (inv_pos.mpr hn) (A.elliptic r hr i)
  · intro r hr t ht
    dsimp only [G]
    rw [A.homogeneous r hr t ht,mul_left_comm]
  · dsimp only [G]
    rw [A.normalized,inv_mul_cancel₀ hn.ne']
  · intro r hr σ
    dsimp only [G]
    rw [A.symmetric r hr σ]

end Orlicz.Christoffel
