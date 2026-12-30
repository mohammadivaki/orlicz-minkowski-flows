import Orlicz.ChristoffelEmbeddingGeometry
import Orlicz.ChristoffelEmbeddingLimit

/-! # The flow (5.1) and the stationary hypersurface of Theorem 5.1 -/

noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open ParabolicCurvature ParabolicCurvature.Analysis ParabolicCurvature.Evolution

namespace Orlicz.Christoffel

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 850000

variable {n k : ℕ} {a b p t T : ℝ} {F : (Fin n → ℝ) → ℝ}
    {f : Ambient n → ℝ} {P : Point n → ℝ} {u : ℝ → Ambient n → ℝ}

/-- The limiting hypersurface has support g. -/
theorem surface_with_support (E : Speed k p f F P) {g : Ambient n → ℝ}
    (hs : Steady P (rootDomain n) g) :
    ∃ M : EuclideanSurface n, (∀ x : Directions n, M.s x = g x.val) ∧ ∀ x : Directions n,
      f x.val * M.s x ^ (1-p) * F (fun i => (M.κ x i)⁻¹) ^ k = 1 := by
  obtain ⟨B,hB,hb⟩ := support_model hs.1 (fun x => (hs.2 x).1.2)
  subst g
  refine ⟨fromSupport B hb,fun x => by rw [fromSupport_s],fun x => ?_⟩
  have he := (hs.2 x).2
  rw [E.value _ (hs.2 x).1 _ (data_radii B hb x) (unit_norm x)] at he
  change f x.val * B.s x.val ^ ((2:ℝ)-p) * F (B.radii x) ^ k - B.s x.val = 0 at he
  rw [show (2:ℝ)-p = 1-p+1 by ring,Real.rpow_add_one (B.positive x).ne'] at he
  rw [fromSupport_s]
  change f x.val * B.s x.val ^ (1-p) * F (fun i => (B.radii x i)⁻¹⁻¹) ^ k = 1
  simp only [inv_inv]
  apply mul_right_cancel₀ (B.positive x).ne'
  linear_combination he

/-- The solution starting from the small sphere satisfies the vector
equation (5.1). Its supports converge in every spatial derivative to the
support of a hypersurface satisfying the equation of Theorem 5.1. -/
theorem theorem_5_1_flow (hn : 0 < n) (hk : 0 < k) (hp : (k:ℝ)+1 < p)
    (hf : PositiveSmooth f) (hroot : SphericalTest f (p+k-1) 1) (H : Assumption51 F) :
    ∃ (a : ℝ) (u : ℝ → Ambient n → ℝ) (g : Ambient n → ℝ)
      (W : Motion.Parametrized k p f F a u) (M : EuclideanSurface n),
      0 < a ∧ Analysis.Converges u g ∧
      (∀ x : Directions n, Tendsto (fun t => Embedding.support (W.x t) x) atTop (𝓝 (M.s x))) ∧
      (∀ x : Directions n, M.s x = g x.val) ∧
      ∀ x : Directions n, f x.val * M.s x ^ (1-p) * F (fun i => (M.κ x i)⁻¹) ^ k = 1 := by
  obtain ⟨P,E⟩ := speed_exists hn hk p hf H
  obtain ⟨a,b,A⟩ := initial_sphere E H hf hp
  have hc := curvature_control hn E H hf hp hk hroot A
  obtain ⟨u,hu,S,⟨B⟩⟩ := PolarFlow.long_time hn hk H hf E A hc
  let w := fun t => DualSupport.dual (u t)
  have hw : w 0 = fun _ => a := by unfold w; rw [hu,PolarFlow.sphere_value A.inner]
  have hS : Global P (rootDomain n) w := fun T hT => PolarFlow.flow hn H hf E hT (S T hT)
  obtain ⟨W⟩ := Motion.parametrized E hS hw
  obtain ⟨g,hs,hlim,hpt⟩ := PolarFlow.steady_with_limit hn H hf hp E A hu S B
  obtain ⟨M,hM,he⟩ := surface_with_support E hs
  refine ⟨a,w,g,W,M,A.inner,hlim,fun x => ?_,hM,he⟩
  rw [hM x]
  apply (hpt x).congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  exact (W.support t ht x).symm

end Orlicz.Christoffel
