import Orlicz.CounterChartBase
import ChristoffelMinkowski.LabelFlowRotation

/-! # Reflection in the equatorial plane -/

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


def flipLinear : Rotation 2 where
  toFun u := !₂[u 0,u 1,-u 2]
  invFun u := !₂[u 0,u 1,-u 2]
  map_add' u v := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' c u := by ext i; fin_cases i <;> simp
  left_inv u := by ext i; fin_cases i <;> simp
  right_inv u := by ext i; fin_cases i <;> simp
  norm_map' u := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq]
    rw [coordinates,coordinates]
    simp

def flip : Directions 2 ≃ₜ Directions 2 := Newton.sphereIso flipLinear

@[simp] theorem flip_x (u : Directions 2) : (flip u).val 0 = u.val 0 := rfl
@[simp] theorem flip_y (u : Directions 2) : (flip u).val 1 = u.val 1 := rfl
@[simp] theorem flip_z (u : Directions 2) : (flip u).val 2 = -u.val 2 := rfl

@[simp] theorem flip_flip (u : Directions 2) : flip (flip u) = u := by
  apply Subtype.ext
  ext i
  fin_cases i <;> simp

def Symmetric (v : Directions 2 → ℝ) : Prop := ∀ u, v (flip u) = v u

variable {v q : Directions 2 → ℝ}

theorem Symmetric.add (hv : Symmetric v) (hq : Symmetric q) :
    Symmetric (fun u => v u + q u) := fun u => congrArg₂ (· + ·) (hv u) (hq u)

theorem Symmetric.sub (hv : Symmetric v) (hq : Symmetric q) :
    Symmetric (fun u => v u - q u) := fun u => congrArg₂ (· - ·) (hv u) (hq u)

theorem Symmetric.smul (hv : Symmetric v) (a : ℝ) :
    Symmetric (fun u => a * v u) := fun u => congrArg (a * ·) (hv u)

theorem Hp_symmetric (ε x y : ℝ) : Symmetric (Hp ε x y) := by
  intro u
  simp [Hp,H,Hext,cubic,real_inner_smul_left,e_inner]

theorem g_symmetric (ε : ℝ) : Symmetric (g ε) := by
  intro u
  have he : Hext ε ∘ flipLinear = Hext ε := by
    funext x
    change Hext ε !₂[x 0,x 1,-x 2] = Hext ε x
    simp [Hext,cubic]
  have h := LabelFlow.density_rotate flipLinear 2 (Hext ε) u
  rw [he] at h
  exact h.symm

theorem f_symmetric (hε : Small ε) : Symmetric (f ε) := by
  intro u
  rw [f_apply hε,f_apply hε,g_symmetric]

theorem weight_symmetric (ε : ℝ) (p : ℝ × ℝ) : Symmetric (weight ε p) := by
  intro u
  rw [weight,weight,g_symmetric,Hp_symmetric]

theorem basis_symmetric (p : ℝ × ℝ) (i : Fin 2) : Symmetric fun u => ⟪basis p i,u.val⟫ := by
  intro u
  fin_cases i <;> simp [basis_inner_zero,basis_inner_one]

theorem Symmetric.third_moment (hv : Symmetric v) (ε : ℝ) (p : ℝ × ℝ) :
    ∫ u, weight ε p u * v u * u.val 2 ∂area 2 = 0 := by
  let k := fun u : Directions 2 => weight ε p u * v u * u.val 2
  have hi : ∫ u, k (flip u) ∂area 2 = ∫ u, k u ∂area 2 :=
    (Newton.sphereIso_preserving flipLinear).integral_comp flip.measurableEmbedding k
  have he (u) : k (flip u) = - k u := by
    simp [k,weight_symmetric ε p u,hv u]
  simp_rw [he,integral_neg] at hi
  change ∫ u, k u ∂area 2 = 0
  linarith

end Time

end Orlicz.Counter
