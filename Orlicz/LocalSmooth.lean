import Orlicz.LocalJet
import Orlicz.FirstVariation
import ParabolicCurvature.LabelsExtension

/-! # Smoothness of the support functions up to time zero

The solution in radial coordinates is constant along each ray.
We extend it across the initial time by Seeley's reflection and multiply
by the radial coordinate to recover the homogeneous support function.
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open ParabolicCurvature ParabolicCurvature.Analysis ParabolicCurvature.Evolution

namespace Orlicz.Scalar

variable {n : ℕ}

theorem smoothTime {P : Point n → ℝ} {f : Profile n} {ϕ : ℝ → ℝ} {X : Path n}
    (E : Operator f ϕ P)
    (hs : ∀ t ∈ X.D, ∃ T : ℝ, 0 < T ∧ t < T ∧ Ico 0 T ⊆ X.D ∧
      ∃ u, Analysis.Flow P (rootDomain n) (Icc 0 T) u ∧
        ∀ z ∈ Ico 0 T, ∀ x : Directions n, X.h z x = u z x.val) : X.SmoothTime := by
  intro t ht
  obtain ⟨T,hT,htT,hD,u,H,hu⟩ := hs t ht
  obtain ⟨S,hS,he⟩ := reflect_left hT (H.joint_smooth hT (rootDomain_open n) E.smooth)
  refine ⟨T,htT,hD,fun z y => ‖y‖ * S z y,?_,?_⟩
  · intro z hz
    funext y
    dsimp only
    rw [he (show z ∈ Ici 0 from hz.1)]
    by_cases hy : y = 0
    · simp [hy,Spherical.extend]
    rw [H.radial z (Ico_subset_Icc_self hz),Spherical.extend,dite_eq_right hy,hu z hz]
    simp [Continuation.directionOf,hy,Continuation.unit]
  · intro z hz x
    have hn : x.val ≠ 0 := norm_ne_zero_iff.mp ((unit_norm x).trans_ne one_ne_zero)
    exact ((contDiffAt_norm ℝ hn).comp (z,x.val) contDiffAt_snd).mul (hS z hz x)

end Orlicz.Scalar
