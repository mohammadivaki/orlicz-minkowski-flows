import Orlicz.ChristoffelSpeed
import ChristoffelMinkowski.GuanMaInverseMatrix
import ChristoffelMinkowski.GuanMaVariation

/-! # The inverse radii matrix in Step 4

The calculation in a parallel frame follows the first proof of [38, Lemma 2.7].
Adapted from RadiiFlow.FirstProofInverse, with a doubly stochastic matrix
for the diagonal of the inverse form.
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open ParabolicCurvature ParabolicCurvature.Analysis ParabolicCurvature.Evolution

namespace Orlicz.Christoffel

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000

variable {n : ℕ}

open Spherical.Newton Homotopy GuanMa GuanMa.Parallel Pinching
namespace InverseForm
variable (u : Directions n) (B : WeakLimit.Support (Ambient n) n)
    (i a : Fin n) {m : ℝ}

def supportLine (B : WeakLimit.Support (Ambient n) n) (u : Directions n)
    (a : Fin n) (s : ℝ) := B.s (point B u a s).val

@[simp] theorem support_zero : supportLine B u a 0 = B.s u.val := by simp [supportLine]

theorem support_smooth : ContDiffAt ℝ ∞ (supportLine B u a) 0 := by
  apply (B.smooth (point B u a 0)).comp (f:=fun s => (point B u a s).val) 0
  simp only [point,circle]
  fun_prop

theorem at_axis : Newton.component B B.s u a = B.radii u a := by
  have he := quadratic B u (basis B u a)
  simp [OrthonormalBasis.inner_eq_ite] at he
  rw [Newton.component,hess_apply,OrthonormalBasis.inner_eq_ite,ite_eq_left rfl]
  unfold form at he
  rw [show ⟪(basis B u a).val,(basis B u a).val⟫ = (1:ℝ) from
    show ⟪basis B u a,basis B u a⟫ = (1:ℝ) by simp] at he
  linarith

theorem support_twice : twice (supportLine B u a) = B.radii u a - B.s u.val := by
  have he := component_radius B B.smooth u a
  rw [at_axis] at he
  obtain ⟨d,hd,hd'⟩ := he
  have he' : deriv (supportLine B u a) =ᶠ[𝓝 (0:ℝ)] d := hd.mono fun _ hx => hx.deriv
  exact (hd'.congr_of_eventuallyEq he').deriv

def along (s : ℝ) : Inverse.Sq n := Matrix.of (pathMatrix B u a s)

theorem along_zero : along u B a 0 = Matrix.diagonal (B.radii u) := by
  ext i j
  rw [along,path_initial,Matrix.of_apply,Matrix.diagonal_apply]
  rfl

theorem along_smooth : Inverse.SmoothAt (along u B a) := fun j k => entry_smooth B u a j k

theorem along_first (j k : Fin n) :
    Inverse.first (along u B a) j k = covariant B u a j k :=
  (entry_deriv B u a j k).deriv

theorem along_inverse_second (hs : B.Strict) :
    Inverse.second (along u B a)⁻¹ i i =
      (2 * ∑ j, (covariant B u i a j)^2 / B.radii u j - second B u a i) /
        (B.radii u i)^2 := by
  have he (j k) : Inverse.first (along u B a) j k = Inverse.first (along u B a) k j := by
    rw [along_first,along_first,symmetric]
  rw [Inverse.second_inv (along_smooth u B a) (hs u) (along_zero u B a) he]
  have h (j) : Inverse.first (along u B a) i j = covariant B u i a j := by
    rw [along_first,interchange]
  simp only [h]
  rfl


theorem inverse_diagonal (hs : B.Strict) (s : ℝ) :
    ∃ M ∈ doublyStochastic ℝ (Fin n), ∀ j, (along u B a s)⁻¹ j j =
      Matrix.mulVec M (B.radii (point B u a s))⁻¹ j := by
  let r := B.radii (point B u a s)
  let P := principalFrame 1 r 0 0 0 0
  obtain ⟨C,hC,hw,he⟩ := spectral B u a s (P:=P) rfl
  let R : Inverse.Sq n := Matrix.of fun i j => C j i
  let U : Inverse.Sq n := Matrix.of C
  have hu : R * U = 1 := by
    ext j k
    rw [Matrix.mul_apply,Matrix.one_apply]
    exact hC j k
  have hA : along u B a s = R * Matrix.diagonal r * U := by
    ext j k
    rw [Matrix.mul_apply,along,Matrix.of_apply,he]
    exact Finset.sum_congr rfl fun p _ => by
      rw [Matrix.mul_diagonal,mul_comm (R j p)]
      rfl
  have hD : Matrix.diagonal r * Matrix.diagonal r⁻¹ = (1:Inverse.Sq n) := by
    rw [Matrix.diagonal_mul_diagonal]
    have hr (j) : 0 < r j := hs _ _
    simpa only [Pi.inv_apply,mul_inv_cancel₀ (hr _).ne'] using
      (Matrix.diagonal_one (n:=Fin n) (α:=ℝ))
  have hi : (along u B a s)⁻¹ = R * Matrix.diagonal r⁻¹ * U := by
    apply Matrix.inv_eq_right_inv
    rw [hA,← mul_assoc,← mul_assoc,mul_assoc _ U R,mul_eq_one_comm.mp hu,mul_one,
      mul_assoc R,hD,mul_one,hu]


  let M := Matrix.of fun j l => C l j * C l j
  refine ⟨M,mem_doublyStochastic_iff_sum.mpr
    ⟨fun _ _ => mul_self_nonneg _,fun j => by simpa [M] using hC j j,hw⟩,?_⟩
  intro j
  rw [hi,Matrix.mul_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.mul_diagonal]
  change C l j * (r l)⁻¹ * C l j = C l j * C l j * (r l)⁻¹
  ring

theorem inverse_le (hs : B.Strict) (s : ℝ) {c : ℝ}
    (hm : ∀ j, (B.radii (point B u a s) j)⁻¹ ≤ c) :
    (along u B a s)⁻¹ i i ≤ c := by
  obtain ⟨M,hM,he⟩ := inverse_diagonal u B a hs s
  rw [he]
  have hw := mem_doublyStochastic_iff_sum.mp hM
  calc
    _ ≤ ∑ j, M i j * c := Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (hm j) (hw.1 _ _)
    _ = c := by rw [← Finset.sum_mul,hw.2.1,one_mul]

/-- At the maximum m of the inverse form divided by h, the function
mh−r¹¹ has a minimum. -/
theorem inverse_row (hs : B.Strict)
    (hm : ∀ v j, (B.s v.val * B.radii v j)⁻¹ ≤ m)
    (he : m = (B.s u.val * B.radii u i)⁻¹) :
    2 * (∑ j, (covariant B u i a j)^2 / B.radii u j) +
      (1-B.radii u i/B.s u.val) * B.radii u a ≤ second B u i a := by
  have hh := B.positive u
  have hr := hs u i
  have hq := jet_of_smooth (support_smooth u B a)
  have hc := Inverse.inv_smooth (along_smooth u B a) (Inverse.det_ne (hs u) (along_zero u B a))
  have hd := (hq.scale m).sub (jet_of_smooth (hc i i))
  have hi : m * B.s u.val - (B.radii u i)⁻¹ = 0 := by rw [he]; field_simp; ring
  rw [support_zero,Inverse.inv_zero (hs u) (along_zero u B a),Matrix.diagonal_apply_eq,
    Pi.inv_apply,hi] at hd
  have hmin (s) : 0 ≤ m * supportLine B u a s - (along u B a)⁻¹ s i i := by
    apply sub_nonneg.mpr
    apply inverse_le u B i a hs
    intro j
    rw [supportLine,← div_le_iff₀ (B.positive _),div_eq_mul_inv,← mul_inv_rev]
    exact hm _ _
  have hx := (hd.minimum hmin).2
  change 0 ≤ m * twice (supportLine B u a) - Inverse.second (along u B a)⁻¹ i i at hx
  have h₂ : twice (supportLine B u a) = B.radii u a - B.s u.val := by
    exact support_twice u B a
  rw [he,h₂,along_inverse_second u B i a hs] at hx
  have hcomm := commutator B u i a
  change second B u i a - second B u a i = _ at hcomm
  field_simp at hx ⊢
  linarith only [hx,congrArg (fun y => y * B.s u.val) hcomm]


theorem inverse_contraction (hs : B.Strict)
    (hm : ∀ v j, (B.s v.val * B.radii v j)⁻¹ ≤ m)
    (he : m = (B.s u.val * B.radii u i)⁻¹) :
    Inverse.second (along u B i)⁻¹ a a ≤
      (B.radii u i / B.s u.val - 1) * (B.radii u a)⁻¹ := by
  have hr := hs u a
  rw [along_inverse_second u B a i hs]
  simp_rw [interchange B u a i]
  rw [div_le_iff₀ (sq_pos_of_pos hr),mul_assoc,show (B.radii u a)⁻¹ * B.radii u a ^ 2 = B.radii u a by field_simp]
  linarith only [inverse_row u B i a hs hm he]

end InverseForm

end Orlicz.Christoffel
