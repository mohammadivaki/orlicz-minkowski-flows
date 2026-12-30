import Orlicz.PrincipalFrame
import ChristoffelMinkowski.GuanMaEntries
import ChristoffelMinkowski.NewtonDensity

/-! # The spatial tensors in the prescribed principal frame

We use the basis selected in PrincipalFrame. The polarization argument
is adapted from NewtonDensity.principal_form and the symmetry of third
derivatives from GuanMaCommutator in ChristoffelMinkowski.
-/

noncomputable section

open Set Filter Topology MeasureTheory ConvexBody
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace Orlicz

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 850000

variable {n : ℕ}

open Homotopy

theorem Surface.extend_smooth (M : Surface n) : Newton.Smooth (Spherical.extend M.h) := by
  intro u
  have hu : u.val ≠ 0 := norm_ne_zero_iff.mp ((norm_dir u).trans_ne one_ne_zero)
  refine (M.smooth.contDiffAt (isOpen_compl_singleton.mem_nhds hu)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_compl_singleton.mem_nhds hu] with w hw
  change w ≠ 0 at hw
  rw [Spherical.extend,dite_eq_right hw]
  change ‖w‖ * M.K.innerSupportFun (‖w‖⁻¹ • w) = _
  rw [← innerSupportFun_smul_of_nonneg _ _ (norm_nonneg _),smul_inv_smul₀
    (norm_ne_zero_iff.mpr hw)]

namespace PrincipalTensor
open Newton Metric

variable {s : Ambient n → ℝ} {u : Directions n} {r : Fin n → ℝ}

theorem tangent_frame (e : OrthonormalBasis (Fin n) ℝ (Tangent u)) :
    Frame u.val (fun i => (e i).val) := by
  have hp (i) : ⟪u.val,(e i).val⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp (e i).prop
  refine ⟨norm_eq_of_mem_sphere u, hp, e.inner_eq_ite, ?_⟩
  intro y
  let v : Tangent u := ⟨project u.val y, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    (project_normal (norm_eq_of_mem_sphere u) y)⟩
  have he (i) : ⟪e i,v⟫ = ⟪(e i).val,y⟫ := by
    change ⟪(e i).val,project u.val y⟫ = _
    rw [project, inner_sub_right, real_inner_smul_right, real_inner_comm u.val (e i).val,
      hp i, mul_zero, sub_zero]
  have h := e.sum_repr' v
  simp only [he] at h
  simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using!
    congrArg (fun z : Tangent u => z.val) h


theorem in_basis (hs : Smooth s) (e : OrthonormalBasis (Fin n) ℝ (Tangent u))
    (he : ∀ (v : Directions n) (ho : ⟪u.val,v.val⟫ = 0),
      HasRadius u v ho (fun w => s w.val) (∑ i, r i * ⟪e i, tangentVector u v ho⟫^2)) :
    (fun i j => form s u.val (e i).val (e j).val) = diag r := by
  have hq (v : Tangent u) :
      form s u.val v.val v.val = ∑ i, r i * ⟪e i,v⟫ ^ 2 := by
    by_cases hv : v = 0
    · simp [hv, form]
    let w := ‖v‖⁻¹ • v
    have hn : ‖w‖ = 1 := by rw [show w = _ from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
    let d : Directions n := ⟨w.val, by rw [mem_sphere, dist_zero_right]; exact hn⟩
    have ho : ⟪u.val, d.val⟫ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.prop
    have h := radius_unique (has_radius hs u d ho) (he d ho)
    have hw : form s u.val w.val w.val = ∑ i, r i * ⟪e i,w⟫ ^ 2 := by
      have hh : ⟪w.val, w.val⟫ = 1 := by
        rw [real_inner_self_eq_norm_sq, show ‖w.val‖ = 1 from hn, one_pow]
      rw [form, hh]
      refine Eq.trans ?_ h
      rw [hess_apply]
      change _ = fderiv ℝ (fderiv ℝ s) u.val w.val w.val - _ * ⟪w.val,w.val⟫ + _
      rw [hh]
      ring
    have hx : v = ‖v‖ • w := (smul_inv_smul₀ (norm_ne_zero_iff.mpr hv) v).symm
    conv_lhs => rw [hx]
    calc
      _ = ‖v‖ ^ 2 * form s u.val w.val w.val := by
        simp only [form, Submodule.coe_smul_of_tower, map_smul, smul_apply, smul_eq_mul,
          real_inner_smul_left, real_inner_smul_right]
        ring
      _ = _ := by
        rw [hw, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        conv_rhs => rw [hx, real_inner_smul_right]
        ring
  funext i j
  have hp : form s u.val (e i + e j : Tangent u).val (e i + e j : Tangent u).val =
      form s u.val (e i).val (e i).val + form s u.val (e j).val (e j).val +
        2 * form s u.val (e i).val (e j).val := by
    simp only [form, Submodule.coe_add, map_add, add_apply, inner_add_left, inner_add_right,
      (hs u).isSymmSndFDerivAt (by simp) (e i).val (e j).val, real_inner_comm (e i).val (e j).val]
    ring
  rw [hq, hq, hq] at hp
  have hm : form s u.val (e i).val (e j).val = ∑ m, r m * ⟪e m,e i⟫ * ⟪e m,e j⟫ := by
    have ht : (∑ m, r m * ⟪e m,e i + e j⟫ ^ 2) =
        (∑ m, r m * ⟪e m,e i⟫ ^ 2) + (∑ m, r m * ⟪e m,e j⟫ ^ 2) +
        2 * ∑ m, r m * ⟪e m,e i⟫ * ⟪e m,e j⟫ := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ => by rw [inner_add_right]; ring
    linarith
  rw [hm]
  simp [OrthonormalBasis.inner_eq_ite, mul_ite, diag]
  by_cases h : i = j
  · simp [h]
  · simp [h, Ne.symm h]


section Symmetry
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E}

private theorem third_swap (h : ContDiffAt ℝ 3 f x) (a b c : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x a b c =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x a c b := by
  have he : (fun y => fderiv ℝ (fderiv ℝ f) y b c) =ᶠ[𝓝 x]
      fun y => fderiv ℝ (fderiv ℝ f) y c b := by
    filter_upwards [h.eventually (by simp)] with y hy
    exact hy.isSymmSndFDerivAt (by norm_num) _ _
  have hd := ((h.fderiv_right (m := 2) (by norm_num)).fderiv_right
    (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hi (v w : E) := ((hd.hasFDerivAt.clm_apply (hasFDerivAt_const v x)).clm_apply
    (hasFDerivAt_const w x)).fderiv
  have hh := he.fderiv_eq (𝕜 := ℝ)
  rw [hi, hi] at hh
  simpa using DFunLike.congr_fun hh a


end Symmetry

theorem swap {x : Ambient n} (hs : ContDiffAt ℝ ∞ s x) (a b c : Ambient n) :
    third s x a b c = third s x b a c := by
  have h3 := hs.of_le (show 3 ≤ (∞ : ℕ∞ω) by simp)
  have hd := hs.fderiv_right (m:=∞) (by simp)
  rw [third,third,third_swap h3 a c b,hd.isSymmSndFDerivAt (by simp) a b,
    third_swap h3 b a c,hs.isSymmSndFDerivAt (by simp) x a,
    hs.isSymmSndFDerivAt (by simp) x b,real_inner_comm b a]
  ring

end PrincipalTensor

namespace Path

variable (X : Path n) (x : X.Points)

theorem axis_frame : Newton.Frame x.2.val (fun i => (X.axis x i).val) :=
  PrincipalTensor.tangent_frame (X.basis x)

theorem axis_diag : (Matrix.of fun i j =>
    Newton.form (Spherical.extend (X.h x.1.val)) x.2.val (X.axis x i).val (X.axis x j).val) =
    Matrix.diagonal (X.r x) := by
  have h := PrincipalTensor.in_basis (r:=X.r x) (X.M x.1.val).extend_smooth (X.basis x)
    (by simp only [extend_dir]; exact ((X.M x.1.val).principal x.2).2.choose_spec)
  ext i j
  rw [Matrix.of_apply,Matrix.diagonal_apply]
  exact congrFun (congrFun h i) j

def A (i j k : Fin n) :=
  Newton.third (Spherical.extend (X.h x.1.val)) x.2.val
    (X.axis x i).val (X.axis x j).val (X.axis x k).val

theorem A_codazzi (i j k : Fin n) : X.A x i j k = X.A x j i k :=
  PrincipalTensor.swap ((X.M x.1.val).extend_smooth x.2) _ _ _

def parallelAxis (j i : Fin n) (t : ℝ) : Ambient n :=
  if i = j then -Real.sin t • x.2.val + Real.cos t • (X.axis x j).val else (X.axis x i).val

def supportMatrix (j : Fin n) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i k => Newton.form (Spherical.extend (X.h x.1.val)) (X.geodesic x j t).2.val
    (X.parallelAxis x j i t) (X.parallelAxis x j k t)

def B (j i : Fin n) := deriv (deriv (fun t => X.supportMatrix x j t i i)) 0

end Path

end Orlicz
