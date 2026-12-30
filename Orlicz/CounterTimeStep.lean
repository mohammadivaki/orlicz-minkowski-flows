import Orlicz.CounterTimeLinear
import Orlicz.CounterVolBase

/-! # The expansion of the time map in translation coordinates

The derivative of the coordinate map is applied after evaluation at
the end of the cylinder. On the homogeneous linear solution the two
translation components vanish. On the inhomogeneous solution they are
the time integral of the projected forcing.
-/

noncomputable section

open Set Metric Filter Topology
open scoped ContDiff

namespace Orlicz.Counter.Time

set_option maxHeartbeats 600000

variable {X Y V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup V] [NormedSpace ℝ V]

abbrev Coordinates (V : Type*) := (ℝ × ℝ) × ℝ × V

/-- Linear data for the expansion of the time map. The map `chart`
uses the endpoint value of the displacement. -/
structure Slice (X Y V : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup V] [NormedSpace ℝ V] where
  z : X
  P : X → Y
  D : X →L[ℝ] Y
  W : Y →L[ℝ] X
  seed : ℝ × V →L[ℝ] X
  chart : X → Coordinates V
  tangent : X →L[ℝ] Coordinates V
  proj : V →L[ℝ] V
  decay : V →L[ℝ] V
  center : Y →L[ℝ] ℝ × ℝ

variable {S : Slice X Y V} {p : ℝ × ℝ} {K δ E T r : ℝ} {u : Pair}

/-- Spectral hypotheses on the homogeneous equation, Taylor bounds
for the chart, and estimates of the time-independent source. -/
structure Splitting (S : Slice X Y V) (p : ℝ × ℝ) (u : Pair) (T K δ r : ℝ) : Prop where
  analytic : Bounds S.P S.z S.D S.W K δ
  seed : ‖S.seed‖ ≤ K
  tangent : ‖S.tangent‖ ≤ K
  chart : ∀ b, ‖b‖ ≤ r →
    ‖S.chart b - ((p,0,0) + S.tangent b)‖ ≤ K * ‖b‖ ^ 2
  stable : ∀ w, S.proj w = w → ‖S.decay w‖ ≤ ‖w‖ / 4
  homogeneous : ∀ β w, S.proj w = w →
    S.tangent (linear S.D S.W (S.seed (β,w))) =
      ((0,0),Real.exp (2*T)*β,S.decay w)
  forced : ∀ a, (S.tangent (S.W a)).1 = T • S.center a
  gradient : ‖S.center (S.P S.z) - (u 0,u 1)‖ ≤ K * δ^2

def chartError (K : ℝ) := K * (radius K)^2 + K * remainder K

def constant (K T : ℝ) := chartError K + |T| *K + K^3

theorem chartError_pos (hK : 1 ≤ K) : 0 < chartError K := by
  have hk := zero_lt_one.trans_le hK
  have hr := remainder_pos hK
  unfold chartError
  positivity

theorem constant_pos (hK : 1 ≤ K) (T : ℝ) : 0 < constant K T := by
  have hk := zero_lt_one.trans_le hK
  have hc := chartError_pos hK
  unfold constant
  positivity

/-- The two translation coordinates have error of order E². For
the other components the source contributes an additional term of
order δ. -/
structure Estimates (p : ℝ × ℝ) (β : ℝ) (w : V) (u : Pair) (T C δ E : ℝ)
    (out : Coordinates V) : Prop where
  first : |out.1.1 - p.1 - T * u 0| ≤ C * E^2
  second : |out.1.2 - p.2 - T * u 1| ≤ C * E^2
  unstable : |out.2.1 - Real.exp (2*T) * β| ≤ C * (δ + E^2)
  stable : ‖out.2.2‖ ≤ ‖w‖/4 + C * (δ + E^2)

namespace Splitting

variable (A : Splitting S p u T K δ r)

include A

theorem forcing :
    ‖S.tangent (S.W (S.P S.z))‖ ≤ K^3 * δ := by
  have hk := A.analytic.K_pos.le
  exact ((S.tangent.le_of_opNorm_le A.tangent _).trans
    (mul_le_mul_of_nonneg_left ((S.W.le_of_opNorm_le A.analytic.solution _).trans
      (mul_le_mul_of_nonneg_left A.analytic.source hk)) hk)).trans_eq (by ring)

theorem translation (hd : δ ≤ E) :
    ‖(S.tangent (S.W (S.P S.z))).1 - (T*u 0,T*u 1)‖ ≤ |T| *K*E^2 := by
  have hh : (T*u 0,T*u 1) = T • (u 0,u 1) := rfl
  rw [A.forced,hh,← smul_sub,norm_smul,Real.norm_eq_abs,mul_assoc]
  exact mul_le_mul_of_nonneg_left (A.gradient.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ A.analytic.nonneg hd _) A.analytic.K_pos.le))
      (abs_nonneg _)

theorem compose {q b : X} (hr : radius K * E ≤ r)
    (hb : ‖b‖ ≤ radius K * E)
    (h : ‖b - (linear S.D S.W q + S.W (S.P S.z))‖ ≤ remainder K * E^2) :
    ‖S.chart b - ((p,0,0) + S.tangent (linear S.D S.W q) + S.tangent (S.W (S.P S.z)))‖ ≤
      chartError K * E^2 := by
  have hk := A.analytic.K_pos.le
  rw [add_assoc, ← map_add]
  apply (norm_sub_le_norm_sub_add_norm_sub _ ((p,0,0)+S.tangent b) _).trans
  rw [add_sub_add_left_eq_sub, ← map_sub]
  exact (add_le_add ((A.chart b (hb.trans hr)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb 2) hk))
    ((S.tangent.le_of_opNorm_le A.tangent _).trans (mul_le_mul_of_nonneg_left h hk))).trans_eq
      (by unfold chartError; ring)

theorem estimates {β : ℝ} {w : V} {b : X} (hw : S.proj w = w)
    (hd : δ ≤ E) (hr : radius K * E ≤ r)
    (hb : ‖b‖ ≤ radius K * E)
    (h : ‖b - (linear S.D S.W (S.seed (β,w)) + S.W (S.P S.z))‖ ≤ remainder K * E^2) :
    Estimates p β w u T (constant K T) δ E (S.chart b) := by
  have hh := A.compose hr hb h
  rw [A.homogeneous β w hw] at hh
  have hc := A.translation hd
  have hf := A.forcing
  let v := S.tangent (S.W (S.P S.z))
  let a := chartError K * E ^ 2
  have ht : ‖(S.chart b).1 - (p + v.1)‖ ≤ a := by
    simpa only [Prod.fst_sub, Prod.fst_add, show ((0,0):ℝ × ℝ) = 0 from rfl, add_zero, v, a]
      using (norm_fst_le _).trans hh
  have hu : ‖(S.chart b).2 - ((Real.exp (2*T)*β,S.decay w) + v.2)‖ ≤ a := by
    simpa only [Prod.snd_sub,Prod.snd_add, show ((0,0):ℝ × V) = 0 from rfl, zero_add, v, a]
      using (norm_snd_le _).trans hh
  have hk := A.analytic.K_pos
  have hδ := A.analytic.nonneg
  have hb' : a + K^3 * δ ≤ constant K T * (δ + E^2) := by
    have hc' := chartError_pos A.analytic.constant
    unfold a constant
    nlinarith [mul_nonneg hc'.le hδ,
      mul_nonneg (mul_nonneg (abs_nonneg T) hk.le) (add_nonneg hδ (sq_nonneg E)),
      mul_nonneg (pow_pos hk 3).le (sq_nonneg E)]
  have he : ‖(S.chart b).1 - p - (T*u 0,T*u 1)‖ ≤ constant K T * E^2 := by
    apply (norm_sub_le_norm_sub_add_norm_sub _ v.1 _).trans
    rw [sub_sub]
    apply (add_le_add ht hc).trans
    unfold a constant
    nlinarith [mul_nonneg (pow_pos hk 3).le (sq_nonneg E)]
  have hd' : ‖(S.chart b).2 - (Real.exp (2*T)*β,S.decay w)‖ ≤ constant K T * (δ + E^2) := by
    apply (norm_le_norm_sub_add _ v.2).trans
    rw [sub_sub]
    exact (add_le_add hu ((norm_snd_le _).trans hf)).trans hb'
  refine ⟨?_,?_,?_,?_⟩
  · exact (norm_fst_le _).trans he
  · exact (norm_snd_le _).trans he
  · exact (norm_fst_le _).trans hd'
  · rw [add_comm]
    exact (norm_le_norm_sub_add _ (S.decay w)).trans
      (add_le_add ((norm_snd_le _).trans hd') (A.stable w hw))

theorem solve [CompleteSpace X] {β : ℝ} {w : V} (hw : S.proj w = w)
    (hd : δ ≤ E) (hβ : |β| ≤ E) (hw' : ‖w‖ ≤ E)
    (hr : radius K * E ≤ r) (hsmall : K * (K * (1 + radius K)) * E ≤ 1/2) :
    ∃ b : X, ‖b‖ ≤ radius K * E ∧
      b = S.seed (β,w) + S.W (S.P (S.z+b) - S.D (b-S.seed (β,w))) ∧
      Estimates p β w u T (constant K T) δ E (S.chart b) := by
  have hq : ‖S.seed (β,w)‖ ≤ K * E :=
    (S.seed.le_of_opNorm_le A.seed _).trans (mul_le_mul_of_nonneg_left
      (by rw [Prod.norm_def,Real.norm_eq_abs]; exact max_le hβ hw') A.analytic.K_pos.le)
  obtain ⟨b,hb,he,ha⟩ := A.analytic.solve hd hq hsmall
  exact ⟨b,hb,he,A.estimates hw hd hr hb ha⟩

end Splitting

end Orlicz.Counter.Time
