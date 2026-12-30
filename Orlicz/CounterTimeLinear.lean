import ChristoffelMinkowski.ShortContraction

/-! # The finite-time perturbation estimate

The operator W solves the linearized equation with zero initial data on
the given interval. The reference jet z and the initial perturbation q
are constant in time. We linearize at z with the plateau speed. The
variation of the derivative of the true speed incurs the term Kδ.
-/

noncomputable section

open Set Metric Filter Topology
open scoped ContDiff NNReal

namespace Orlicz.Counter.Time

set_option maxHeartbeats 600000

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {P : X → Y} {z : X} {D : X →L[ℝ] Y} {W : Y →L[ℝ] X} {K δ E : ℝ}

def radius (K : ℝ) : ℝ := 8*K^3

def remainder (K : ℝ) : ℝ := K * (K * (1 + radius K)) * radius K

theorem radius_pos (hK : 1 ≤ K) : 0 < radius K := by
  have : 0 < K := zero_lt_one.trans_le hK
  unfold radius
  positivity

theorem remainder_pos (hK : 1 ≤ K) : 0 < remainder K := by
  have : 0 < K := zero_lt_one.trans_le hK
  have := radius_pos hK
  unfold remainder
  positivity

/-- Uniform bounds on the linear solver, the plateau linearization, and
the true right hand side on the fixed parabolic cylinder. -/
structure Bounds (P : X → Y) (z : X) (D : X →L[ℝ] Y) (W : Y →L[ℝ] X)
    (K δ : ℝ) : Prop where
  constant : 1 ≤ K
  nonneg : 0 ≤ δ
  solution : ‖W‖ ≤ K
  linear_bound : ‖D‖ ≤ K
  source : ‖P z‖ ≤ K * δ
  smooth : Differentiable ℝ P
  difference : ‖fderiv ℝ P z - D‖ ≤ K * δ
  variation : ∀ u, ‖fderiv ℝ P u - fderiv ℝ P z‖ ≤ K * ‖u - z‖

/-- The extension of the initial perturbation by the homogeneous
linear equation. -/
def linear (D : X →L[ℝ] Y) (W : Y →L[ℝ] X) :=
  ContinuousLinearMap.id ℝ X + W.comp D

@[simp] theorem linear_apply (D : X →L[ℝ] Y) (W : Y →L[ℝ] X) (q : X) :
    linear D W q = q + W (D q) := rfl

/-- The corrected jet. The variable b denotes the displacement from z. -/
def update (P : X → Y) (z : X) (D : X →L[ℝ] Y) (W : Y →L[ℝ] X)
    (q b : X) := q + W (P (z+b) - D (b-q))

theorem update_zero (P : X → Y) (z : X) (D : X →L[ℝ] Y) (W : Y →L[ℝ] X) (q : X) :
    update P z D W q 0 = linear D W q + W (P z) := by
  simp only [update,add_zero,zero_sub,map_neg,sub_neg_eq_add,map_add,linear_apply]
  abel

namespace Bounds

variable (A : Bounds P z D W K δ)

include A

theorem K_pos : 0 < K := zero_lt_one.trans_le A.constant

theorem linear_norm : ‖linear D W‖ ≤ 1 + K * K := by
  apply (norm_add_le _ _).trans
  exact add_le_add ContinuousLinearMap.norm_id_le
    ((W.opNorm_comp_le _).trans (mul_le_mul A.solution A.linear_bound (norm_nonneg _) A.K_pos.le))

theorem derivative (q b : X) :
    HasFDerivAt (update P z D W q) (W.comp (fderiv ℝ P (z+b) - D)) b := by
  have he := ((A.smooth (z+b)).hasFDerivAt.comp b
    ((hasFDerivAt_id (𝕜 := ℝ) b).const_add z)).sub
      (D.hasFDerivAt.comp b ((hasFDerivAt_id (𝕜 := ℝ) b).sub_const q))
  exact (W.hasFDerivAt.comp b he).const_add q

theorem update_lip {q u v : X} (hd : δ ≤ E) (hu : ‖u‖ ≤ radius K * E)
    (hv : ‖v‖ ≤ radius K * E) :
    ‖update P z D W q u - update P z D W q v‖ ≤
      K * (K * (1 + radius K)) * E * ‖u - v‖ := by
  apply (convex_closedBall (0:X) (radius K * E)).norm_image_sub_le_of_norm_fderiv_le
    (fun p _ => (A.derivative q p).differentiableAt) _
    (mem_closedBall_zero_iff.mpr hv) (mem_closedBall_zero_iff.mpr hu)
  intro b hb
  have h := mem_closedBall_zero_iff.mp hb
  have hp := A.K_pos
  rw [(A.derivative q b).fderiv]
  apply (W.opNorm_comp_le _).trans
  have hz : ‖fderiv ℝ P (z+b) - D‖ ≤ K * (radius K * E) + K * E := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (fderiv ℝ P z) _).trans
      (add_le_add ((A.variation _).trans ?_)
        (A.difference.trans (mul_le_mul_of_nonneg_left hd hp.le)))
    rw [add_sub_cancel_left]
    exact mul_le_mul_of_nonneg_left h hp.le
  exact (mul_le_mul A.solution hz (norm_nonneg _) hp.le).trans_eq (by ring)

theorem at_zero {q : X} (hd : δ ≤ E) (hq : ‖q‖ ≤ K * E) :
    ‖update P z D W q 0‖ ≤ radius K * E / 2 := by
  rw [update_zero]
  have hk := A.constant
  have hk' := A.K_pos.le
  have he := A.nonneg.trans hd
  apply (norm_add_le _ _).trans
  refine (add_le_add (((linear _ _).le_of_opNorm_le A.linear_norm q).trans
    (mul_le_mul_of_nonneg_left hq (by positivity)))
    ((W.le_of_opNorm_le A.solution _).trans (mul_le_mul_of_nonneg_left
      (A.source.trans (mul_le_mul_of_nonneg_left hd hk')) hk'))).trans ?_
  have h : K ≤ K*K := by nlinarith
  have h' : K*K ≤ K^3 := by nlinarith [mul_le_mul_of_nonneg_left h hk']
  rw [radius]
  nlinarith [mul_le_mul_of_nonneg_right h he, mul_le_mul_of_nonneg_right h' he,
    mul_nonneg (pow_nonneg hk' 3) he]

theorem solve [CompleteSpace X] {q : X} (hd : δ ≤ E) (hq : ‖q‖ ≤ K * E)
    (hsmall : K * (K * (1 + radius K)) * E ≤ 1/2) :
    ∃ b : X, ‖b‖ ≤ radius K * E ∧
      b = q + W (P (z+b) - D (b-q)) ∧
      ‖b - (linear D W q + W (P z))‖ ≤ remainder K * E^2 := by
  let S := closedBall (0:X) (radius K * E)
  have he := A.nonneg.trans hd
  have hr := mul_nonneg (radius_pos A.constant).le he
  have hz : (0:X) ∈ S := mem_closedBall_self hr
  have lip (u : X) (hu : u ∈ S) (v : X) (hv : v ∈ S) :
      ‖update P z D W q u - update P z D W q v‖ ≤ 1/2 * ‖u-v‖ :=
    (A.update_lip hd (mem_closedBall_zero_iff.mp hu) (mem_closedBall_zero_iff.mp hv)).trans
      (mul_le_mul_of_nonneg_right hsmall (norm_nonneg _))
  have hm : MapsTo (update P z D W q) S S := by
    intro b hb
    have h := lip b hb 0 hz
    rw [sub_zero] at h
    apply mem_closedBall_zero_iff.mpr
    have hh := norm_le_norm_sub_add (update P z D W q b) (update P z D W q 0)
    linarith [A.at_zero hd hq, mem_closedBall_zero_iff.mp hb]
  have hc : ContractingWith (1/2) (hm.restrict _ _ _) := by
    refine ⟨by norm_num,lipschitzWith_iff_dist_le_mul.mpr (fun x y => ?_)⟩
    change dist (update P z D W q x) (update P z D W q y) ≤ ((1/2:ℝ≥0):ℝ) * dist x.val y.val
    rw [dist_eq_norm,dist_eq_norm,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
    exact lip x x.prop y y.prop
  obtain ⟨b,hb,hb',_⟩ := ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete hm hc
    hz (edist_ne_top _ _)
  have hi := mem_closedBall_zero_iff.mp hb
  have hi' : update P z D W q b = b := hb'
  refine ⟨b,hi,hi'.symm,?_⟩
  have hl := A.update_lip (q:=q) hd hi (mem_closedBall_zero_iff.mp hz)
  rw [hi',update_zero,sub_zero] at hl
  have hk := A.K_pos
  have hk' := radius_pos A.constant
  exact hl.trans ((mul_le_mul_of_nonneg_left hi (by positivity)).trans_eq (by
    unfold remainder; ring))

end Bounds

end Orlicz.Counter.Time
