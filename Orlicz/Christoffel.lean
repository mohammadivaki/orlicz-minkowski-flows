import Orlicz.ChristoffelElementary
import Orlicz.ChristoffelExistence
import Orlicz.ChristoffelStationary

/-! # Theorem 5.1. The prescribed Lₚ curvature equation -/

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


/-- The stationary equation in terms of the principal radii. -/
theorem surface (E : Speed k p f F P) {g : Ambient n → ℝ}
    (hs : Steady P (rootDomain n) g) :
    ∃ M : EuclideanSurface n, ∀ x : Directions n,
      f x.val * M.s x ^ (1-p) * F (fun i => (M.κ x i)⁻¹) ^ k = 1 := by
  obtain ⟨B,hB,hb⟩ := support_model hs.1 (fun x => (hs.2 x).1.2)
  subst g
  refine ⟨fromSupport B hb,fun x => ?_⟩
  have he := (hs.2 x).2
  rw [E.value _ (hs.2 x).1 _ (data_radii B hb x) (unit_norm x)] at he
  change f x.val * B.s x.val ^ ((2:ℝ)-p) * F (B.radii x) ^ k - B.s x.val = 0 at he
  rw [show (2:ℝ)-p = 1-p+1 by ring,Real.rpow_add_one (B.positive x).ne'] at he
  rw [fromSupport_s]
  change f x.val * B.s x.val ^ (1-p) * F (fun i => (B.radii x i)⁻¹⁻¹) ^ k = 1
  simp only [inv_inv]
  apply mul_right_cancel₀ (B.positive x).ne'
  linear_combination he

/-- Theorem 5.1. Here `SphericalTest f (p+k-1) 1` is positivity of
the spherical Hessian of f^(1/(p+k-1)) plus this function times the metric.
The hypersurface is parametrized by its Gauss map. -/
theorem theorem_5_1 (hn : 0 < n) (hk : 0 < k) (hp : (k:ℝ)+1 < p)
    (hf : PositiveSmooth f) (hroot : SphericalTest f (p+k-1) 1) (H : Assumption51 F) :
    ∃ M : EuclideanSurface n, ∀ x : Directions n,
      f x.val * M.s x ^ (1-p) * F (fun i => (M.κ x i)⁻¹) ^ k = 1 := by
  obtain ⟨P,E⟩ := speed_exists hn hk p hf H
  obtain ⟨a,b,A⟩ := initial_sphere E H hf hp
  have hc := curvature_control hn E H hf hp hk hroot A
  obtain ⟨u,hu,S,⟨B⟩⟩ := PolarFlow.long_time hn hk H hf E A hc
  obtain ⟨g,hs⟩ := PolarFlow.steady hn H hf hp E A hu S B
  exact surface E hs

end Orlicz.Christoffel
