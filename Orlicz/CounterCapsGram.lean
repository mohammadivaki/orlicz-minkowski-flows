import Orlicz.CounterCapsJacobian

/-! # The Gram determinant and its smooth square root -/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace Orlicz.Counter

set_option maxHeartbeats 600000
set_option synthInstance.maxSize 1024

def factor (ε : ℝ) (p : Param) := (R+p.1)*(R+p.1-2*ε*Real.sin p.2)

theorem scales_pos (ε : ℝ) :
    ∀ᶠ p in 𝓝 (0 : Param), 0 < R+p.1 ∧ 0 < R+p.1-2*ε*Real.sin p.2 := by
  have ha : Continuous (fun p : Param => R+p.1) := by fun_prop
  have hb : Continuous (fun p : Param => R+p.1-2*ε*Real.sin p.2) := by fun_prop
  exact ((ha.tendsto 0).eventually (lt_mem_nhds (by norm_num [R]))).and
    ((hb.tendsto 0).eventually (lt_mem_nhds (by norm_num [R])))

namespace Chart

variable {ε : ℝ} (C : Chart ε)

def col (q : Param × Plane) (i : Fin 2) := C.D q.1 q.2 (EuclideanSpace.basisFun (Fin 2) ℝ i)

theorem gram (q : Param × Plane) :
    C.jac q ^ 2 = ⟪C.col q 0,C.col q 0⟫ * ⟪C.col q 1,C.col q 1⟫ -
      ⟪C.col q 0,C.col q 1⟫ * ⟪C.col q 1,C.col q 0⟫ := by
  have hh := (C.D q.1 q.2).toLinearMap.normDet_sq_eq_det_gram
    (EuclideanSpace.basisFun (Fin 2) ℝ)
  simpa only [RCLike.ofReal_real_eq_id,id,Matrix.det_fin_two,Matrix.gram_apply] using! hh

theorem jac_zero : ∀ᶠ p in 𝓝 (0 : Param), C.jac (p,0) = 1 / Real.sqrt (factor ε p) := by
  filter_upwards [C.D_zero,scales_pos ε] with p hp hs
  have h₀ : C.col (p,0) 0 = (1 / Real.sqrt (R+p.1)) • transverse p.2 := by
    simp [col,hp]
  have h₁ : C.col (p,0) 1 =
      (1 / Real.sqrt (R+p.1-2*ε*Real.sin p.2)) • vertical := by
    simp [col,hp]
  have ht : ⟪transverse p.2,transverse p.2⟫ = 1 := by
    rw [coordinates]
    simpa [transverse,sq] using Real.sin_sq_add_cos_sq p.2
  have hv : ⟪vertical,vertical⟫ = 1 := by rw [coordinates]; simp [vertical]
  have hh : ⟪transverse p.2,vertical⟫ = 0 := by rw [coordinates]; simp [vertical,transverse]
  apply (sq_eq_sq₀ (C.D p 0).normDet_nonneg (by positivity)).mp
  change C.jac (p,0) ^ 2 = _
  rw [gram,h₀,h₁]
  simp only [real_inner_smul_left,real_inner_smul_right,ht,hv,hh,mul_zero,zero_mul,sub_zero,
    mul_one,← sq,div_pow,one_pow,Real.sq_sqrt hs.1.le,Real.sq_sqrt hs.2.le,
    Real.sq_sqrt (show 0 ≤ factor ε p from mul_nonneg hs.1.le hs.2.le)]
  unfold factor
  rw [div_mul_div_comm,one_mul]

theorem jac_sq_smooth : ContDiff ℝ ∞ (fun q => C.jac q ^ 2) := by
  have hh (i : Fin 2) : ContDiff ℝ ∞ (fun q => C.col q i) :=
    C.D_smooth.clm_apply contDiff_const
  simp_rw [gram]
  exact (((hh 0).inner ℝ (hh 0)).mul ((hh 1).inner ℝ (hh 1))).sub
    (((hh 0).inner ℝ (hh 1)).mul ((hh 1).inner ℝ (hh 0)))

theorem jac_regular : ∀ᶠ q in 𝓝 (0 : Param × Plane),
    ContDiffAt ℝ ∞ C.jac q ∧ Function.Injective (C.D q.1 q.2) := by
  have h₀ : 0 < C.jac 0 := by
    change 0 < C.jac (0,0)
    rw [C.jac_zero.self_of_nhds]
    norm_num [factor,R]
  filter_upwards [C.jac_sq_smooth.continuous.continuousAt (x := 0)
    |>.eventually (lt_mem_nhds (pow_pos h₀ 2))] with q hq
  have h₁ : C.jac q ≠ 0 := fun h => by simp [h] at hq
  constructor
  · have hs : C.jac = (fun q => Real.sqrt (C.jac q ^ 2)) :=
      funext fun p => (Real.sqrt_sq (C.D p.1 p.2).normDet_nonneg).symm
    rw [hs]
    exact C.jac_sq_smooth.contDiffAt.sqrt hq.ne'
  · exact LinearMap.ker_eq_bot.mp
      (not_not.mp (mt LinearMap.normDet_eq_zero_iff_ker_ne_bot.mpr h₁))

theorem global_jac : ∃ J : Param × Plane → ℝ, ContDiff ℝ ∞ J ∧ J =ᶠ[𝓝 0] C.jac :=
  extend_germ (C.jac_regular.mono fun _ h => h.1)

end Chart

end Orlicz.Counter
