import Orlicz.LocalJet
import ParabolicCurvature.Analysis.Spatial
import ParabolicCurvature.ParabolicFlow

/-! The construction extends the short-time argument in
`ParabolicCurvature.ParabolicLocal` and `ParabolicCurvature.Analysis`
to a perturbation of the initial support and a scalar function of time.
The linear solver is frozen at the limiting initial hypersurface. -/

noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff NNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical ChristoffelMinkowski.Short
open TauCeti TauCeti.ParabolicSpaceTime
open ParabolicCurvature.Analysis

namespace Orlicz.Forced

variable {α : ℝ≥0} {T : ℝ} {n : ℕ}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 900000

attribute [local instance] derivativesGroup derivativesSpace bilinearGroup bilinearSpace
  dualGroup dualSpace derivativesFinite

variable {s : Ambient n → ℝ} {G : Point n → ℝ} {U : Set (Point n)}

/-- The extra coordinate in the normal direction of the spherical gradient
records the integral of the prescribed lower order coefficient. -/
def offset (x : Ambient n) : Point n := ((0,0,0),x)

def shift (z : Point n) (q : ℝ) : Point n := z + q • offset z.1.1

structure Seed (D : Problem α T G U s) where
  d : Ambient n → ℝ
  smooth : Newton.Smooth d
  q : ℝ → ℝ
  b : Jets n α T
  bound : ‖b‖ ≤ D.ε
  value : ∀ x : Directions n, ∀ t : Icc (0:ℝ) T, b (slabMk x t) =
    D.b (slabMk x t) + (data d x.val - data s x.val) + q t • offset x.val
  orbit : ∀ {x : Ambient n} {Q : Ambient n → Rotation n}, SmoothRotations Q x →
    ContDiffAt ℝ ∞ (fun y => twist (Q y) b) x

variable {D : Problem α T G U s}
structure Lift (S : Seed D) where
  Y : Jets n α T
  u : ℝ → Ambient n → ℝ
  near : ‖Y - D.Z‖ ≤ D.R/4
  initial : u 0 = S.d
  spatial : ∀ t : ℝ, ∀ x : Directions n, ContDiffAt ℝ 2 (u t) x.val
  trace : ∀ (x : Directions n) (t : Icc (0:ℝ) T), Y (slabMk x t) = shift (data (u t) x.val) (S.q t)
  rate : ∀ (x : Directions n) (t : Icc (0:ℝ) T), HasDerivWithinAt (fun r => u r x.val)
    (G (Y (slabMk x t))) (Icc 0 T) t

/-- Subtract the first time Taylor polynomial of the solution.
The linearized operator acts on the remainder with zero initial data. -/
theorem Seed.evolution (S : Seed D) : Nonempty (Lift S) := by
  have hb : Contraction.Small D.Z D.R D.ε (fun _ => S.b) := by
    refine ⟨fun _ _ => S.bound,fun _ _ _ _ => ?_⟩
    rw [sub_self,norm_zero]
    exact mul_nonneg ((norm_nonneg _).trans S.bound) (norm_nonneg _)
  obtain ⟨Y,hy,hfix⟩ := D.frozen.exists_solution D.scales hb
  have hm : Y ∈ closedBall D.Z D.R := by
    rw [mem_closedBall,dist_eq_norm]
    linarith [D.scales.Rpos]
  let g := D.P Y - D.P D.Z - fderiv ℝ D.P D.Z (Y - D.Z - S.b)
  obtain ⟨w,hw₀,hw,he⟩ := D.solve.solve g
  let f := speed G s
  let u := fun t x => S.d x + t * f x + w t x
  have hs (x : Directions n) : ContDiffAt ℝ 2 S.d x.val := (S.smooth x).of_le (by simp)
  have hf (x : Directions n) (t : ℝ) : ContDiffAt ℝ 2 (fun y => t * f y) x.val :=
    contDiffAt_const.mul ((D.speed_cd x).of_le
      (by simp))
  have heq : Y - D.Z - S.b = D.W g := by
    change Y = D.Z + S.b + D.W g at hfix
    exact (congrArg (fun U => U - D.Z - S.b) hfix).trans (by abel)
  refine ⟨⟨Y,u,hy,?_,fun t x => ((hs x).add (hf x t)).add (hw t).contDiffAt,?_,?_⟩⟩
  · funext x
    simp [u,hw₀]
  · intro x t
    change Y = D.Z + S.b + D.W g at hfix
    rw [hfix,HolderSpace.add_apply,HolderSpace.add_apply,D.initial,space_slabMk,
      S.value,D.seed_value,(he x t).1]
    unfold u
    rw [shift]
    change _ = data (fun x => S.d x + (t:ℝ) * f x + w t x) x.val + S.q t • offset x.val
    rw [data_add ((hs x).add (hf x t)) (hw t).contDiffAt,data_add (hs x) (hf x t)]
    unfold f
    abel
  · intro x t
    have ha := ((((hasDerivAt_id' (t:ℝ)).mul_const (f x.val)).const_add
      (S.d x.val)).hasDerivWithinAt (s := Icc 0 T)).add (he x t).2
    apply ha.congr_deriv
    unfold g f ParabolicCurvature.Analysis.speed
    rw [HolderSpace.sub_apply,HolderSpace.sub_apply,(D.inside Y hm _).2,
      (D.inside D.Z (mem_closedBall_self D.scales.Rpos.le) _).2,D.initial,D.derivative,
      heq,(he x t).1,space_slabMk]
    ring


namespace Lift
variable {S : Seed D} (H : Lift S)

theorem mem : H.Y ∈ closedBall D.Z D.R := by
  rw [mem_closedBall,dist_eq_norm]
  linarith [H.near,D.scales.Rpos]

theorem equation (x : Directions n) (t : Icc (0:ℝ) T) :
    shift (data (H.u t) x.val) (S.q t) ∈ U ∧ HasDerivWithinAt (fun r => H.u r x.val)
      (G (shift (data (H.u t) x.val) (S.q t))) (Icc 0 T) t := by
  rw [← H.trace]
  exact ⟨(D.inside H.Y H.mem _).1,H.rate x t⟩

end Lift


end Orlicz.Forced
