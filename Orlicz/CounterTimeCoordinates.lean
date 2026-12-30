import Orlicz.CounterTimeStep
import Orlicz.CounterTimeContinuity

/-! # The estimates for one spatial perturbation

The spectral estimates are required only on the chosen admissible jet.
The projected forcing estimate includes the full time interval.
-/

noncomputable section
namespace Orlicz.Counter.Time

set_option maxHeartbeats 600000

variable {X Y V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup V] [NormedSpace ℝ V]

def totalBound (K : ℝ) := chartError K + K + K^3 + radius K

theorem radius_le {K : ℝ} (hK : 1 ≤ K) : radius K ≤ totalBound K := by
  have hp := chartError_pos hK
  unfold totalBound
  linarith [pow_pos (zero_lt_one.trans_le hK) 3]

theorem totalBound_pos {K : ℝ} (hK : 1 ≤ K) : 0 < totalBound K := (radius_pos hK).trans_le (radius_le hK)

variable {P : X → Y} {z : X} {D : X →L[ℝ] Y} {W : Y →L[ℝ] X}
    {K δ E T β : ℝ} {q b : X} {p : ℝ × ℝ} {w v : V} {u : Pair}

theorem Solved.estimates (A : Bounds P z D W K δ) (H : Solved P z D W q K E b)
    (hd : δ ≤ E) {L : X →L[ℝ] Coordinates V} (hL : ‖L‖ ≤ K)
    {out : Coordinates V} (hc : ‖out - ((p,0,0) + L b)‖ ≤ K * ‖b‖ ^ 2)
    (he : L (linear D W q) = ((0,0),Real.exp (2*T)*β,v))
    (hv : ‖v‖ ≤ ‖w‖ / 4)
    (hf : ‖(L (W (P z))).1 - T • (u 0,u 1)‖ ≤ K * δ^2) :
    Estimates p β w u T (totalBound K) δ E out := by
  have hk := A.K_pos
  have hδ := A.nonneg
  let a := chartError K * E^2
  let s := L (W (P z))
  have hs : ‖s‖ ≤ K^3 * δ :=
    ((L.le_of_opNorm_le hL _).trans
      (mul_le_mul_of_nonneg_left ((W.le_of_opNorm_le A.solution _).trans
      (mul_le_mul_of_nonneg_left A.source hk.le)) hk.le)).trans_eq (by ring)
  have hh : ‖out - ((p,0,0) + ((0,0),Real.exp (2*T)*β,v) + s)‖ ≤ a := by
    rw [← he,add_assoc]
    unfold s
    rw [← map_add]
    apply (norm_sub_le_norm_sub_add_norm_sub _ ((p,0,0)+L b) _).trans
    rw [add_sub_add_left_eq_sub, ← map_sub]
    exact (add_le_add (hc.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) H.size 2) hk.le))
      ((L.le_of_opNorm_le hL _).trans (mul_le_mul_of_nonneg_left H.expansion hk.le))).trans_eq
      (by unfold a chartError; ring)
  have ht : ‖out.1 - (p + s.1)‖ ≤ a := by
    simpa only [Prod.fst_sub,Prod.fst_add,show ((0,0):ℝ × ℝ) = 0 from rfl,add_zero]
      using (norm_fst_le _).trans hh
  have hu : ‖out.2 - ((Real.exp (2*T)*β,v) + s.2)‖ ≤ a := by
    simpa only [Prod.snd_sub,Prod.snd_add,show ((0,0):ℝ × V) = 0 from rfl,zero_add]
      using (norm_snd_le _).trans hh
  have hr := radius_pos A.constant
  have hc' := chartError_pos A.constant
  have h₁ : ‖out.1 - p - (T*u 0,T*u 1)‖ ≤ totalBound K * E^2 := by
    apply (norm_sub_le_norm_sub_add_norm_sub _ s.1 _).trans
    rw [sub_sub]
    refine (add_le_add ht (hf.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hδ hd 2) hk.le))).trans ?_
    unfold a totalBound
    nlinarith [mul_nonneg (pow_pos hk 3).le (sq_nonneg E),mul_nonneg hr.le (sq_nonneg E)]
  have h₂ : ‖out.2 - (Real.exp (2*T)*β,v)‖ ≤ totalBound K * (δ + E^2) := by
    apply (norm_le_norm_sub_add _ s.2).trans
    rw [sub_sub]
    refine (add_le_add hu ((norm_snd_le _).trans hs)).trans ?_
    unfold a totalBound
    nlinarith [mul_nonneg hc'.le hδ,mul_nonneg hk.le (add_nonneg hδ (sq_nonneg E)),
      mul_nonneg (pow_pos hk 3).le (sq_nonneg E),mul_nonneg hr.le (add_nonneg hδ (sq_nonneg E))]
  refine ⟨(norm_fst_le _).trans h₁,(norm_snd_le _).trans h₁,
    (norm_fst_le _).trans h₂,?_⟩
  rw [add_comm]
  exact (norm_le_norm_sub_add _ v).trans (add_le_add ((norm_snd_le _).trans h₂) hv)

end Orlicz.Counter.Time
