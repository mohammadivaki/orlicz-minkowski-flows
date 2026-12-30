import Orlicz.PrincipalMatrix

/-! # Parallel transport along the great circles of the principal frame

The computations in GuanMaCommutator and GuanMaEntries are made here
for the frame of the given surface, with its original order of the radii.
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

open Newton Real
namespace Path

variable (X : Path n) (x : X.Points) (j i : Fin n) (t : ℝ)

@[simp] theorem principal_geodesic_zero : X.geodesic x j 0 = x := X.frame.γ₀ x j

@[simp] theorem parallelAxis_zero : X.parallelAxis x j i 0 = (X.axis x i).val := by
  by_cases h : i = j <;> simp [parallelAxis,h]

theorem axis_inner (a b : Fin n) :
    ⟪(X.axis x a).val,(X.axis x b).val⟫ = if a = b then 1 else 0 :=
  (X.basis x).inner_eq_ite _ _

theorem axis_inner_normal : ⟪(X.axis x i).val,x.2.val⟫ = 0 := by
  rw [real_inner_comm,X.axis_normal]

theorem parallel_tangent : ⟪(X.geodesic x j t).2.val,X.parallelAxis x j i t⟫ = 0 := by
  have hx : ⟪x.2.val,x.2.val⟫ = 1 := by simp
  by_cases h : i = j
  · simp only [geodesic,circle,parallelAxis,h,↓reduceIte,inner_add_left,inner_add_right,
      real_inner_smul_left,real_inner_smul_right,X.axis_inner_normal,X.axis_normal,X.axis_inner,hx]
    ring
  · simp [geodesic,circle,parallelAxis,h,Ne.symm h,inner_add_left,real_inner_smul_left,
      X.axis_normal,X.axis_inner]

def parallelTangent (j : Fin n) (t : ℝ) (i : Fin n) :
    Tangent (X.geodesic x j t).2 :=
  ⟨X.parallelAxis x j i t,Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    (X.parallel_tangent x j i t)⟩

theorem parallel_orthonormal : Orthonormal ℝ (X.parallelTangent x j t) := by
  refine orthonormal_iff_ite.mpr fun a b => ?_
  have hx : ⟪x.2.val,x.2.val⟫ = 1 := by simp
  change ⟪X.parallelAxis x j a t,X.parallelAxis x j b t⟫ = _
  by_cases ha : a = j <;> by_cases hb : b = j
  · simp only [parallelAxis,ha,hb,↓reduceIte,inner_add_left,inner_add_right,
      real_inner_smul_left,real_inner_smul_right,X.axis_inner_normal,X.axis_normal,X.axis_inner,hx]
    nlinarith [Real.sin_sq_add_cos_sq t]
  · simp [parallelAxis,ha,hb,Ne.symm hb,inner_add_left,real_inner_smul_left,X.axis_normal,X.axis_inner]
  · simp [parallelAxis,ha,hb,inner_add_right,real_inner_smul_right,X.axis_inner_normal,X.axis_inner]
  · simp [parallelAxis,ha,hb,X.axis_inner]

theorem parallel_frame : Newton.Frame (X.geodesic x j t).2.val
    (fun i => X.parallelAxis x j i t) := by
  let _ : Nonempty (Fin n) := ⟨j⟩
  let e := X.basis (X.geodesic x j t)
  let f := OrthonormalBasis.mk (X.parallel_orthonormal x j t)
    ((X.parallel_orthonormal x j t).linearIndependent.span_eq_top_of_card_eq_finrank
      (Module.finrank_eq_card_basis e.toBasis).symm).ge
  have h := PrincipalTensor.tangent_frame f
  simp only [f,OrthonormalBasis.coe_mk] at h
  exact h

theorem matrix_zero : X.supportMatrix x j 0 = Matrix.diagonal (X.r x) := by
  simp only [supportMatrix,principal_geodesic_zero,parallelAxis_zero]
  exact X.axis_diag x

theorem matrix_values :
    (X.supportMatrix x j t).det = X.det (X.geodesic x j t) ∧
    (∑ i, ∑ k, ((X.supportMatrix x j t)⁻¹ i k)^2) =
      Regularity.W X.r (X.geodesic x j t) :=
  (X.M x.1.val).matrix_values _ _ (X.parallel_frame x j t)

theorem matrix_smooth_at (τ : ℝ) (i p : Fin n) :
    ContDiffAt ℝ ∞ (fun t => X.supportMatrix x j t i p) τ := by
  have hc : ContDiffAt ℝ ∞ (fun t => (X.geodesic x j t).2.val) τ := by
    simp only [geodesic,circle]
    fun_prop
  have hv (a) : ContDiffAt ℝ ∞ (X.parallelAxis x j a) τ := by
    unfold parallelAxis
    by_cases h : a = j <;> simp only [h,↓reduceIte] <;> fun_prop
  have h := (X.M x.1.val).extend_smooth (X.geodesic x j τ).2
  have hd := h.fderiv_right (m:=∞) (by simp)
  have he := hd.fderiv_right (m:=∞) (by simp)
  exact (((he.comp (f:=fun t => (X.geodesic x j t).2.val) τ hc).clm_apply (hv p)).clm_apply
    (hv i)).add (((h.comp (f:=fun t => (X.geodesic x j t).2.val) τ hc).sub
      ((hd.comp (f:=fun t => (X.geodesic x j t).2.val) τ hc).clm_apply hc)).mul ((hv i).inner ℝ (hv p)))

theorem matrix_smooth : GuanMa.Inverse.SmoothAt (X.supportMatrix x j) :=
  X.matrix_smooth_at x j 0

theorem geodesic_deriv :
    HasDerivAt (fun t => (X.geodesic x j t).2.val) (X.axis x j).val 0 := by
  simpa only [geodesic,circle,sin_zero,cos_zero,neg_zero,zero_smul,one_smul,zero_add]
    using! (((Real.hasDerivAt_cos 0).smul_const x.2.val).add
      ((Real.hasDerivAt_sin 0).smul_const (X.axis x j).val))

theorem parallelAxis_deriv : HasDerivAt (X.parallelAxis x j i)
    ((-⟪(X.axis x j).val,(X.axis x i).val⟫) • x.2.val) 0 := by
  by_cases h : i = j
  · subst i
    unfold parallelAxis
    simpa only [X.axis_inner,↓reduceIte,sin_zero,cos_zero,neg_zero,zero_smul,one_smul,
      add_zero] using! (((Real.hasDerivAt_sin 0).neg.smul_const x.2.val).add
        ((Real.hasDerivAt_cos 0).smul_const (X.axis x j).val))
  · unfold parallelAxis
    simpa only [X.axis_inner,h,Ne.symm h,↓reduceIte,neg_zero,zero_smul]
      using! hasDerivAt_const (0:ℝ) (X.axis x i).val

private theorem third_derivative {s : Ambient n → ℝ} {a b y z : Ambient n}
    {c v w : ℝ → Ambient n} (h : ContDiffAt ℝ ∞ s (c 0))
    (hc : HasDerivAt c z 0) (ha : HasDerivAt v ((-⟪z,a⟫) • y) 0)
    (hb : HasDerivAt w ((-⟪z,b⟫) • y) 0)
    (hc₀ : c 0 = y) (ha₀ : v 0 = a) (hb₀ : w 0 = b)
    (hya : ⟪a,y⟫ = 0) (hyb : ⟪y,b⟫ = 0) :
    HasDerivAt (fun t => form s (c t) (v t) (w t)) (third s y z a b) 0 := by
  have hd := h.fderiv_right (m:=∞) (by simp)
  have he := hd.fderiv_right (m:=∞) (by simp)
  have hQ := (((he.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hc).clm_apply
    hb).clm_apply ha
  have hR := ((h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hc).sub
    (((hd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hc).clm_apply hc)
  have hG := ha.inner ℝ hb
  refine (hQ.add (hR.mul hG)).congr_deriv ?_
  simp only [Function.comp_apply,ha₀,hb₀,hc₀,map_smul,smul_apply,smul_eq_mul,add_apply,
    real_inner_smul_left,real_inner_smul_right,hya,hyb,third]
  ring

theorem matrix_deriv (p : Fin n) :
    HasDerivAt (fun t => X.supportMatrix x j t i p) (X.A x j i p) 0 := by
  have h := third_derivative (c:=fun t => (X.geodesic x j t).2.val)
    (v:=X.parallelAxis x j i) (w:=X.parallelAxis x j p)
    (s:=Spherical.extend (X.h x.1.val)) (y:=x.2.val)
    (a:=(X.axis x i).val) (b:=(X.axis x p).val) (z:=(X.axis x j).val)
    ((X.M x.1.val).extend_smooth (X.geodesic x j 0).2) (X.geodesic_deriv x j)
    (X.parallelAxis_deriv x j i) (X.parallelAxis_deriv x j p) (by rw [principal_geodesic_zero])
    (X.parallelAxis_zero x j i) (X.parallelAxis_zero x j p)
    (X.axis_inner_normal x i) (X.axis_normal x p)
  exact h

theorem matrix_first (p : Fin n) :
    GuanMa.Inverse.first (X.supportMatrix x j) i p = X.A x j i p :=
  (X.matrix_deriv x j i p).deriv

theorem matrix_symm (p : Fin n) :
    GuanMa.Inverse.first (X.supportMatrix x j) i p =
      GuanMa.Inverse.first (X.supportMatrix x j) p i := by
  have he : (fun t => X.supportMatrix x j t i p) = (fun t => X.supportMatrix x j t p i) := by
    funext t
    have hs := (X.M x.1.val).extend_smooth (X.geodesic x j t).2
    simp only [supportMatrix,Matrix.of_apply,form,Path.h,
      hs.isSymmSndFDerivAt (by simp) (X.parallelAxis x j i t) (X.parallelAxis x j p t),
      real_inner_comm (X.parallelAxis x j i t) (X.parallelAxis x j p t)]
  exact congrArg (fun g => deriv g 0) he

end Path

end Orlicz
