import Orlicz.CounterVolGramBase

/-! # The inverse matrix in the translation variables -/

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Orlicz.Counter

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 650000

namespace Vol

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {B : E → Mat}
    {p : E} {C : ℝ × ℝ → Mat} {q : ℝ × ℝ}

theorem det_smooth (h : ∀ i j, ContDiffAt ℝ ∞ (fun z => B z i j) p) :
    ContDiffAt ℝ ∞ (fun z => (B z).det) p := by
  simp_rw [Matrix.det_fin_two]
  exact ((h 0 0).mul (h 1 1)).sub ((h 0 1).mul (h 1 0))

theorem inv_entry_smooth (h : ∀ i j, ContDiffAt ℝ ∞ (fun z => B z i j) p)
    (hd : (B p).det ≠ 0) (i j : Fin 2) :
    ContDiffAt ℝ ∞ (fun z => (B z)⁻¹ i j) p := by
  have hh := (det_smooth h).inv hd
  simp only [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul,Matrix.adjugate_fin_two]
  apply hh.mul
  fin_cases i <;> fin_cases j
  · exact h 1 1
  · exact (h 0 1).neg
  · exact (h 1 0).neg
  · exact h 0 0

theorem MetricData.inverse (h : MetricData C q) (i j : Fin 2) :
    ContDiffAt ℝ ∞ (fun z => (C z)⁻¹ i j) q :=
  inv_entry_smooth h.smooth h.det.ne' _ _

theorem MetricData.identity (h : MetricData C q) (v : Pair) :
    (C q)⁻¹.mulVec ((C q).mulVec v) = v := by
  rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h.det.ne'),
    Matrix.one_mulVec]

theorem MetricData.transverse (_h : MetricData C q) (d : ℝ) :
    d * (C q)⁻¹ 0 0 - (C q)⁻¹ 1 0 =
      ((C q) 1 0 + (C q) 1 1 * d) / (C q).det := by
  simp only [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul,Matrix.adjugate_fin_two]
  change d * ((C q).det⁻¹ * C q 1 1) - (C q).det⁻¹ * -C q 1 0 = _
  rw [div_eq_mul_inv]
  ring

end Vol

end Orlicz.Counter
