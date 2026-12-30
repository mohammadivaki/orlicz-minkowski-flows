import Orlicz.ChristoffelDualGeometry
import ParabolicCurvature.MovingJets

/-! # The polar normal corresponding to a fixed primal normal -/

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
set_option maxHeartbeats 1500000

open DualSupport (Strict ray)
open Continuation (directionOf)
variable {s : Ambient n → ℝ} {y : Directions n}

theorem position_ray (hs : Strict s) (x : Directions n) :
    position (data s (ray (DualSupport.dual s) x).val) =
      (DualSupport.dual s x.val)⁻¹ • x.val := by
  obtain ⟨y,rfl⟩ := hs.bijective.2 x
  rw [hs.reverse,hs.value,inv_inv,point,DualSupport.ray_smul]

theorem limit_normal (x : Directions n) (hu : ∀ t, 0 ≤ t → Strict (u t))
    (hs : Strict s) (hlim : Analysis.Converges u s)
    {c : ℝ} (hc : 0 < c)
    (hp : Tendsto (fun t => DualSupport.dual (u t) x.val) atTop (𝓝 c)) :
    Tendsto (fun t => ray (DualSupport.dual (u t)) x) atTop
      (𝓝 (ray (DualSupport.dual s) x)) ∧ DualSupport.dual s x.val = c := by
  let v t := ray (DualSupport.dual (u t)) x
  have h (y : Directions n) (hy : MapClusterPt y atTop v) :
      position (data s y.val) = c⁻¹ • x.val := by
    let l := comap v (𝓝 y) ⊓ (atTop : Filter ℝ)
    have : l.NeBot := neBot_inf_comap_iff_map'.mpr hy
    have hl : l ≤ atTop := inf_le_right
    have hv : Tendsto v l (𝓝 y) := tendsto_comap.mono_left inf_le_left
    have hj := Ray.moving_jet hs.smooth hlim hl hv
    have hf : Continuous (position (n:=n)) := by unfold position; fun_prop
    apply tendsto_nhds_unique ((hf.tendsto _).comp hj)
    refine (((hp.inv₀ hc.ne').mono_left hl).smul (tendsto_const_nhds (x:=x.val))).congr' ?_
    filter_upwards [(eventually_ge_atTop (0:ℝ)).filter_mono hl] with t ht
    exact (position_ray (hu t ht) x).symm
  have ht : Tendsto v atTop (𝓝 (ray (DualSupport.dual s) x)) := by
    refine tendsto_nhds_of_unique_mapClusterPt fun y hy => hs.bijective.1 ?_
    rw [hs.reverse']
    change directionOf (LabelFlow.inverseGauss s y.val) = x
    rw [← point,h y hy,directionOf_pos_smul (inv_pos.mpr hc)]
  refine ⟨ht,?_⟩
  have he := h _ ht.mapClusterPt
  rw [position_ray hs] at he
  have he' := congrArg norm he
  rw [norm_smul,norm_smul,unit_norm,mul_one,mul_one,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (hs.dual_pos x)),abs_of_pos (inv_pos.mpr hc)] at he'
  exact inv_injective he'

end PolarFlow

end Orlicz.Christoffel
