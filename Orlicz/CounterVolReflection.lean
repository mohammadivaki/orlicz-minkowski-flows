import Orlicz.CounterVolReflectionBase
import Orlicz.CounterChartProjection
import Orlicz.CounterDecay

/-! # The stable space of symmetric perturbations -/

noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff NNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical ChristoffelMinkowski.Short
open TauCeti TauCeti.ParabolicSpaceTime
open ParabolicCurvature ParabolicCurvature.Analysis ParabolicCurvature.Evolution

namespace Orlicz.Counter

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000

attribute [local instance] derivativesGroup derivativesSpace bilinearGroup bilinearSpace
  dualGroup dualSpace derivativesFinite

namespace Time

variable {α : ℝ≥0} {T ε : ℝ} {p : ℝ × ℝ} {b : Space 2 α} {w : Ambient 2 → ℝ}


theorem Symmetric.project (hs : Symmetric (Chart.value α b))
    (hα : 0 < α) (hα₁ : α < 1) (ε : ℝ) (p : ℝ × ℝ) :
    Symmetric (Chart.value α (Chart.P α ε p b)) := by
  intro u
  rw [Chart.P_apply,Chart.dirs_apply]
  simp only [map_sub,map_add,map_smul,_root_.sub_apply,_root_.add_apply,
    _root_.smul_apply,Chart.value_lift hα hα₁.le,Chart.value_rep (Chart.dir_rep hα hα₁.le p _),
    hs u,Hp_symmetric ε p.1 p.2 u,basis_symmetric p 0 u,basis_symmetric p 1 u]

open Spectrum

theorem Symmetric.stable (hs : Symmetric (Chart.value α b))
    (hα : 0 < α) (hα₁ : α < 1) (hb : Represents b w) (hp : Chart.P α 0 0 b = b) :
    Stable (fun x => w x.val) := by
  obtain ⟨hm,hk⟩ := (Chart.P_fixed_rep hα hα₁.le small_zero (Chart.good_origin small_zero) hb).mp hp
  refine ⟨by simpa only [g_zero,one_mul] using hm,fun a => ?_⟩
  let k := fun i : Fin 3 => fun u : Directions 2 => weight 0 0 u * w u.val * u.val i
  have hc (i : Fin 3) : Integrable (k i) (area 2) :=
    integrable_cont _ ((refWeight.continuous.mul (continuous_slice hb.1)).mul
      (show Continuous (fun u : Directions 2 => u.val i) by fun_prop))
  have h₀ : (∫ u, k 0 u ∂area 2) = 0 := by
    simpa [k,basis_inner_zero,mul_right_comm] using hk 0
  have h₁ : (∫ u, k 1 u ∂area 2) = 0 := by
    have hh : R * (∫ u, k 1 u ∂area 2) = 0 := by
      rw [← integral_const_mul,← hk 1]
      apply integral_congr_ae
      filter_upwards with u
      simp [basis_inner_one,k]
      ring
    exact (mul_eq_zero.mp hh).resolve_left (by norm_num [R])
  have h₂ : (∫ u, k 2 u ∂area 2) = 0 := by
    have he := hs.third_moment 0 0
    simp_rw [Chart.value_rep hb] at he
    exact he
  have he (u : Directions 2) : weight 0 0 u * w u.val * ⟪a,u.val⟫ =
      a 0 * k 0 u + a 1 * k 1 u + a 2 * k 2 u := by
    rw [coordinates]
    unfold k
    ring
  simp_rw [he]
  have hi : Integrable (fun u => a 0 * k 0 u + a 1 * k 1 u) (area 2) :=
    ((hc 0).const_mul (a 0)).add ((hc 1).const_mul (a 1))
  rw [integral_add hi ((hc 2).const_mul _),
    integral_add ((hc 0).const_mul _) ((hc 1).const_mul _)]
  simp only [integral_const_mul,h₀,h₁,h₂,mul_zero,add_zero]

end Time

end Orlicz.Counter
