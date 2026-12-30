import Orlicz.CounterVolRows

/-! # The prescribed gradient on y = a sin(log x)

Multiplication of the graph tangent by x gives a smooth function of
the three independent phase variables. We factor η x⁻⁶ out of both
derivatives prescribed for the Volterra system.
-/

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Orlicz.Counter

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 650000

namespace Vol

variable {a b d x y z : ℝ} {K M : Phase → Pair} {F : ℝ → Pair} {B : ℝ × ℝ → Mat}
    {j : ℕ}

def graph (a : ℝ) (x : ℝ) := (x,gamma a x)
def turn (a : ℝ) (p : Phase) := a * p.2.2
def coef (B : ℝ × ℝ → Mat) (a : ℝ) (i : Fin 2) (p : Phase) : ℝ :=
  B (point a p) i 0 * p.1 + B (point a p) i 1 * turn a p
def coeff (B : ℝ × ℝ → Mat) (a : ℝ) (x : ℝ) (i : Fin 2) : ℝ :=
  B (graph a x) i 0 + B (graph a x) i 1 * deriv (gamma a) x

def correction (B : ℝ × ℝ → Mat) (a : ℝ) (p : Phase) :=
  diff (coef B a 1) p - coef B a 1 p

def target (B : ℝ × ℝ → Mat) (a : ℝ) (p : Phase) : Pair :=
  ![p.1^4 * (p.1 * coef B a 0 p + turn a p * coef B a 1 p),
    4 * coef B a 1 p + p.1^4 * correction B a p]

def Good (B : ℝ × ℝ → Mat) (a b : ℝ) := ∀ p ∈ box b, MetricData B (point a p)

theorem turn_smooth (a : ℝ) : ContDiff ℝ ∞ (turn a) :=
  contDiff_const.mul contDiff_snd.snd

theorem coef_smooth (hB : Good B a b) (i : Fin 2) : Smooth b j (coef B a i) := by
  intro p hp
  have hh (k) := ((hB p hp).smooth i k).comp p (point_smooth a).contDiffAt
  exact (((hh 0).mul contDiffAt_fst).add ((hh 1).mul (turn_smooth a).contDiffAt)).of_le
    (by simp)

theorem correction_smooth (hB : Good B a b) : Smooth b j (correction B a) :=
  fun p hp => (diff_smooth (coef_smooth hB 1) p hp).sub (coef_smooth hB 1 p hp)

theorem target_smooth (hB : Good B a b) : Smooth b j (target B a) := by
  intro p hp
  have h0 := coef_smooth (j:=j) hB 0 p hp
  have h1 := coef_smooth (j:=j) hB 1 p hp
  refine contDiffAt_pi.mpr fun i => ?_
  fin_cases i
  · exact (contDiffAt_fst.pow 4).mul ((contDiffAt_fst.mul h0).add
      (((turn_smooth a).contDiffAt.of_le (by simp)).mul h1))
  exact (contDiffAt_const.mul h1).add ((contDiffAt_fst.pow 4).mul (correction_smooth hB p hp))

theorem turn_value (a : ℝ) (hx : 0 < x) : turn a (phase x) = x * deriv (gamma a) x := by
  rw [(gamma_deriv a hx).deriv]
  unfold turn phase
  dsimp
  field_simp

theorem coef_value (B : ℝ × ℝ → Mat) (a : ℝ) (i : Fin 2) (hx : 0 < x) :
    coef B a i (phase x) = x * coeff B a x i := by
  rw [coef,turn_value _ hx]
  change B (graph a x) i 0 * x + B (graph a x) i 1 * _ = _
  unfold coeff
  ring

theorem target_zero (B : ℝ × ℝ → Mat) (a : ℝ) (hx : 0 < x) :
    err 6 x * target B a (phase x) 0 =
      eta x * coeff B a x 0 + deriv (gamma a) x * (eta x * coeff B a x 1) := by
  change err 6 x * (x^4 * (x * coef B a 0 (phase x) +
    turn a (phase x) * coef B a 1 (phase x))) = _
  rw [turn_value _ hx,coef_value _ _ _ hx,coef_value _ _ _ hx,err]
  field_simp

theorem target_one (B : ℝ × ℝ → Mat) (a : ℝ) (hx : 0 < x) :
    err 6 x * target B a (phase x) 1 =
      4 * err 5 x * coeff B a x 1 + err 2 x * correction B a (phase x) := by
  change err 6 x * (4 * coef B a 1 (phase x) + x^4 * correction B a (phase x)) = _
  rw [coef_value _ _ _ hx]
  unfold err
  field_simp

theorem target_derivative (hB : Good B a b) (hx : x ∈ Ioo 0 b) :
    HasDerivAt (fun t => err 1 t * coef B a 1 (phase t))
      (err 6 x * target B a (phase x) 1) x := by
  have he := (eta_deriv hx.1).mul (hasDerivAt_inv hx.1.ne')
  have hd := diff_deriv (j:=0) (coef_smooth hB 1) hx
  simp only [err,pow_one]
  apply (he.mul hd).congr_deriv
  change _ = _ * (4 * coef B a 1 (phase x) + x^4 * correction B a (phase x))
  rw [correction,smul_eq_mul,Pi.mul_apply]
  have := hx.1
  field_simp
  ring

theorem angular_value (B : ℝ × ℝ → Mat) (a : ℝ) (hx : 0 < x) :
    err 1 x * coef B a 1 (phase x) = eta x * coeff B a x 1 := by
  rw [coef_value _ _ _ hx,err]
  field_simp

end Vol

end Orlicz.Counter
