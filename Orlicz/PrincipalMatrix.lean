import Orlicz.PrincipalTensor
import ChristoffelMinkowski.GuanMaInverseMatrix

/-! # Determinant and curvature norm in any orthonormal tangent frame -/

noncomputable section

open Set Filter Topology MeasureTheory ConvexBody
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace Orlicz

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 850000

variable {n : ℕ}

open Homotopy

open Matrix Newton

namespace PrincipalTensor

theorem conjugate_values {Q U : Matrix (Fin n) (Fin n) ℝ}
    {r : Fin n → ℝ} (hr : ∀ i, 0 < r i) (hU : U * Uᵀ = 1)
    (hQ : Q = U * diagonal r * Uᵀ) :
    Q.det = ∏ i, r i ∧ (∑ i, ∑ j, (Q⁻¹ i j)^2) = ∑ i, ((r i)⁻¹)^2 := by
  have hV := mul_eq_one_comm.mp hU
  have hm (a b : Fin n → ℝ) :
      U * diagonal a * Uᵀ * (U * diagonal b * Uᵀ) =
        U * diagonal (a*b) * Uᵀ := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ Uᵀ U,hV,mul_one,
      Matrix.mul_assoc U (diagonal a),diagonal_mul_diagonal]
    rfl
  constructor
  · have hd : U.det * Uᵀ.det = 1 := by rw [← det_mul,hU,det_one]
    rw [hQ,det_mul,det_mul,det_diagonal,mul_right_comm,hd,one_mul]
  have hi : Q⁻¹ = U * diagonal r⁻¹ * Uᵀ := by
    apply inv_eq_right_inv
    rw [hQ,hm,show r * r⁻¹ = 1 from funext fun i => mul_inv_cancel₀ (hr i).ne',
      show diagonal (1 : Fin n → ℝ) = 1 from diagonal_one,mul_one,hU]
  have hs : Q⁻¹ᵀ = Q⁻¹ := by
    rw [hi,transpose_mul,transpose_mul,transpose_transpose,diagonal_transpose,Matrix.mul_assoc]
  calc
    _ = (Q⁻¹ * Q⁻¹ᵀ).trace := by simp only [trace,diag_apply,Matrix.mul_apply,transpose_apply,sq]
    _ = _ := by
      rw [hs,hi,hm,trace_mul_cycle,hV,one_mul,trace_diagonal]
      simp only [Pi.mul_apply,Pi.inv_apply,sq]

theorem change_basis {s : Ambient n → ℝ} {u : Directions n}
    {e p : Fin n → Ambient n} (he : Frame u.val e) (hp : Frame u.val p)
    {r : Fin n → ℝ} (h : (fun i j => form s u.val (p i) (p j)) = Newton.diag r) :
    ∃ U : Matrix (Fin n) (Fin n) ℝ, U * Uᵀ = 1 ∧
      (Matrix.of fun i j => form s u.val (e i) (e j)) = U * diagonal r * Uᵀ := by
  let U := Matrix.of fun i k => ⟪p k,e i⟫
  refine ⟨U,?_,?_⟩
  · ext i j
    have hh := congrArg (fun v => ⟪v,e j⟫) (hp.expansion (e i))
    simp only [sum_inner,real_inner_smul_left,project,he.normal,zero_smul,sub_zero,he.orth] at hh
    simpa only [Matrix.mul_apply,transpose_apply,U,Matrix.of_apply,Matrix.one_apply] using hh
  have hcoord (i j) : ⟪p i,ambientR s u.val (e j)⟫ = r i * ⟪p i,e j⟫ := by
    have hh := (hp.radii s).coord (e j) i
    have heq (k) : form s u.val (p i) (p k) = Newton.diag r i k := congrFun (congrFun h i) k
    simpa [heq,Newton.diag,ite_mul] using hh
  have hval (i j) : ⟪e i,ambientR s u.val (e j)⟫ = form s u.val (e i) (e j) := by
    simpa [he.orth,mul_ite] using (he.radii s).coord (e j) i
  ext i j
  have hproj := hp.expansion (ambientR s u.val (e j))
  rw [project,(hp.radii s).normal,zero_smul,sub_zero] at hproj
  rw [Matrix.of_apply,← hval,← hproj,inner_sum,Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [real_inner_smul_right,hcoord,Matrix.mul_diagonal,transpose_apply,U,Matrix.of_apply,
    real_inner_comm (p k) (e i)]
  ring

end PrincipalTensor

theorem Surface.matrix_values (M : Surface n) (u : Directions n) (e : Fin n → Ambient n)
    (he : Newton.Frame u.val e) :
    let Q := Matrix.of fun i j => Newton.form (Spherical.extend M.h) u.val (e i) (e j)
    Q.det = M.σ u ∧ (∑ i, ∑ j, (Q⁻¹ i j)^2) = ∑ i, ((M.radii u i)⁻¹)^2 := by
  have hr : PrincipalRadii (fun w => Spherical.extend M.h w.val) u (M.radii u) := by
    simp only [extend_dir]
    exact M.principal u
  obtain ⟨p,hp,h⟩ := Newton.principal_form M.extend_smooth hr
  obtain ⟨U,hU,hQ⟩ := PrincipalTensor.change_basis he hp h
  have hh := PrincipalTensor.conjugate_values hr.1 hU hQ
  rw [← pk_top,M.density] at hh
  exact hh

end Orlicz
