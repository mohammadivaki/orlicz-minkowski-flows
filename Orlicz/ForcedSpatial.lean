import Orlicz.ForcedRotation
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

variable {s : Ambient n → ℝ} {G : Point n → ℝ} {Ω : Set (Point n)}

variable {D : Problem α T G Ω s} {S : Seed D}
namespace Lift


variable
    {x : Ambient n} {Q : Ambient n → Rotation n} (H : Lift S)

theorem rotated_near (h : SmoothRotations Q x) :
    ∀ᶠ y in 𝓝 x, twist (Q y) H.Y ∈ closedBall D.Z D.R ∧
      twist (Q y) D.Z ∈ closedBall D.Z D.R := by
  have hm : twist (Q x) D.Z ∈ ball D.Z (D.R/2) := by
    rw [h.fixed,twist_one]
    exact mem_ball_self (half_pos D.scales.Rpos)
  filter_upwards [(D.orbit h).continuousAt.eventually (isOpen_ball.mem_nhds hm)] with y hy
  rw [dist_eq_norm] at hy
  rw [mem_closedBall,mem_closedBall,dist_eq_norm,dist_eq_norm]
  have hh := dist_triangle (twist (Q y) H.Y) (twist (Q y) D.Z) D.Z
  rw [dist_eq_norm,dist_eq_norm,dist_eq_norm,← map_sub] at hh
  exact ⟨hh.trans (by linarith [(twist_norm (Q y) (H.Y - D.Z)).trans H.near,D.scales.Rpos]),
    by linarith [D.scales.Rpos]⟩


theorem residual_action (R : Rotation n) :
    let M := Contraction.response D.W (fderiv ℝ D.P D.Z)
    let A := transport (α:=α) (T:=T) R
    let V := twist R H.Y
    let Z := twist R D.Z
    let b := twist R S.b
    Contraction.residual D.P D.Z D.W V - M (V - A V) =
      M (A (Z + b)) - D.W (D.P Z) := by
  intro M A V Z b
  have he : D.W (D.P V - D.P Z - fderiv ℝ D.P D.Z (A (V-Z-b))) = A (V-Z-b) :=
    H.rotated_response R
  simp only [M,Contraction.response,Contraction.residual,Contraction.error,add_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,map_add,map_sub] at he ⊢
  linear_combination (norm := abel) -he

theorem smooth_orbit (h : SmoothRotations Q x) :
    ContDiffAt ℝ ∞ (fun y => twist (Q y) H.Y) x := by
  let M := Contraction.response D.W (fderiv ℝ D.P D.Z)
  let A (y) := transport (α:=α) (T:=T) (Q y)
  let g (y) := M (A y (twist (Q y) D.Z + twist (Q y) S.b)) - D.W (D.P (twist (Q y) D.Z))
  let q (y) := M.comp (ContinuousLinearMap.id ℝ _ - A y)
  have hc : ContDiffAt ℝ ∞ A x := transport_cd h
  have hg : ContDiffAt ℝ ∞ g x :=
    (M.contDiff.contDiffAt.comp x (hc.clm_apply ((D.orbit h).add (S.orbit h)))).sub
      (D.W.contDiff.contDiffAt.comp x (D.frozen.smooth.contDiffAt.comp x (D.orbit h)))
  have hq : ContDiffAt ℝ ∞ q x := contDiffAt_const.clm_comp (contDiffAt_const.sub hc)
  apply smooth_parameter D.frozen D.scales _ hg hq
  · simp [q,A,h.fixed]
  · filter_upwards [H.rotated_near h] with y hy
    exact ⟨hy.1,H.residual_action _⟩
  · rw [h.fixed,twist_one]
    linarith [D.scales.Rpos,H.near]


open Continuation
variable (U : Lift S)
theorem value_shift (f : Ambient n → ℝ) (x : Ambient n) (q : ℝ) :
    (shift (data f x) q).1.2.1 = f x := by
  change f x + q • (0:ℝ) = _
  rw [smul_zero,add_zero]

def path (U : Lift S) (y : Ambient n) := ParabolicCurvature.Analysis.Evolution.pathL (directionOf y) U.Y

def normalized (U : Lift S) (t : ℝ) (y : Ambient n) := U.u t (directionOf y).val

theorem path_value (t : Icc (0:ℝ) T) (y : Ambient n) : U.path y t = U.normalized t y := by
  rw [path,ParabolicCurvature.Analysis.Evolution.pathL_apply,U.trace,value_shift]
  rfl

theorem normalized_value (t : ℝ) (u : Directions n) : U.normalized t u.val = U.u t u.val := by
  rw [normalized,direction_unit]

theorem normalized_ray (t : ℝ) (u : Directions n) (r : ℝ) (hr : 0 < r) :
    U.normalized t (r • u.val) = U.normalized t u.val := by
  rw [normalized_value,normalized,directionOf_pos_smul hr]

theorem smooth_path (u : Directions n) : ContDiffAt ℝ ∞ U.path u.val := by
  obtain ⟨Q,hq,hl,hr,he⟩ := LabelFlow.local_rotations u
  have h : SmoothRotations Q u.val := ⟨hq,hl,hr⟩
  have hu : u.val ≠ 0 := norm_ne_zero_iff.mp (by simp)
  apply ((ParabolicCurvature.Analysis.Evolution.pathL u).contDiff.contDiffAt.comp u.val (U.smooth_orbit h)).congr_of_eventuallyEq
  filter_upwards [he,eventually_ne_nhds hu] with y hy hy₀
  ext1 t
  rw [U.path_value,normalized,Function.comp_apply,ParabolicCurvature.Analysis.Evolution.pathL_apply,twist_at,
    U.trace,value_shift]
  change U.u t (directionOf y).val = U.u t (Q y u.val)
  rw [directionOf,dite_eq_right hy₀,hy]
  rfl

theorem normalized_spatial (t : Icc (0:ℝ) T) (u : Directions n) :
    ContDiffAt ℝ ∞ (U.normalized t) u.val := by
  let L : C(Icc (0:ℝ) T,ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ t
  have he : U.normalized t = L ∘ U.path := (funext (U.path_value t)).symm
  rw [he]
  exact L.contDiff.contDiffAt.comp _ (U.smooth_path u)

theorem normalized_equation (x : Directions n) (t : Icc (0:ℝ) T) :
    shift (data (U.normalized t) x.val) (S.q t) ∈ Ω ∧ HasDerivWithinAt (fun r => U.normalized r x.val)
      (G (shift (data (U.normalized t) x.val) (S.q t))) (Icc 0 T) t := by
  have he := delta_congr ((U.normalized_spatial t x).of_le (by simp))
    (U.spatial t x) (U.normalized_value t)
  have hh : data (U.normalized t) x.val = data (U.u t) x.val := by rw [data_eq,data_eq,he]
  rw [hh]
  simp_rw [U.normalized_value]
  exact U.equation x t


end Lift
end Orlicz.Forced
