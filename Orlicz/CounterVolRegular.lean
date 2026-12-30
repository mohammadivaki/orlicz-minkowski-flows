import Orlicz.CounterVolDerivative

/-! # Smoothness at the endpoint and bounds of every order -/

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Orlicz.Counter

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 650000

namespace Vol

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b x : ℝ} {j : ℕ} {F f g : ℝ → E}

structure Solution (b : ℝ) (F : ℝ → E) : Prop where
  pos : 0 < b
  size : b ≤ 1
  vanishes : ∀ t ≤ 0, F t = 0
  cont : ContinuousOn F (Ico 0 b)
  bound : ∃ D : ℝ, 0 ≤ D ∧ ∀ t ∈ Ioo 0 b, ‖F t‖ ≤ D * err 6 t
  terms : ∀ j, Term b F j F

namespace Solution

variable (S : Solution b F)

include S in
theorem at_nonpositive (h : Term b F j f) (hz : ∀ t ≤ 0, f t = 0)
    {t : ℝ} (ht : t ≤ 0) : HasDerivAt f 0 t := by
  rcases ht.lt_or_eq with ht|ht
  · exact (hasDerivAt_const t (0:E)).congr_of_eventuallyEq
      ((eventually_lt_nhds ht).mono fun u hu => hz u hu.le)
  subst t
  rw [hasDerivAt_iff_tendsto_slope_zero,← nhdsLT_sup_nhdsGT,tendsto_sup]
  simp only [zero_add,hz 0 le_rfl,sub_zero]
  constructor
  · exact tendsto_const_nhds.congr' ((eventually_mem_nhdsWithin (a:=(0:ℝ)) (s:=Iio 0)).mono
      fun t ht => by simp only [hz t (mem_Iio.mp ht).le,smul_zero])
  obtain ⟨D,hd,hD⟩ := S.bound
  obtain ⟨C,m,_,H⟩ := Term.growth S.size S.cont hd hD h
  apply squeeze_zero_norm' _ (show Tendsto (fun s => C * err (m+1) s) (𝓝[>] 0) (𝓝 0) by
    simpa using (err_tendsto (m+1)).const_mul C)
  filter_upwards [Ioo_mem_nhdsGT S.pos] with u hu
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hu.1)]
  refine (mul_le_mul_of_nonneg_left (H u hu) (inv_pos.mpr hu.1).le).trans_eq ?_
  unfold err
  ring

variable [CompleteSpace E]

include S in
theorem iterates (m : ℕ) :
    (∀ j, Term b F j (iteratedDeriv m F)) ∧ ∀ t ≤ 0, iteratedDeriv m F t = 0 := by
  induction m with
  | zero => simpa only [iteratedDeriv_zero] using And.intro S.terms S.vanishes
  | succ m ih =>
    rw [iteratedDeriv_succ]
    exact ⟨fun j => Term.deriv_term S.cont (S.terms j) (ih.1 (j+1)),
      fun _ ht => (S.at_nonpositive (ih.1 0) ih.2 ht).deriv⟩

include S in
theorem derivative_bound (m : ℕ) :
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ t ∈ Ioo 0 b, ‖iteratedDeriv m F t‖ ≤ C * err N t := by
  obtain ⟨D,hd,hD⟩ := S.bound
  exact Term.growth S.size S.cont hd hD ((S.iterates m).1 0)

include S in
theorem differentiable (h : Term b F 1 f) (hz : ∀ t ≤ 0, f t = 0) :
    DifferentiableOn ℝ f (Iio b) := by
  intro t ht
  rcases le_or_gt t 0 with h'|h'
  · exact (S.at_nonpositive h hz h').differentiableAt.differentiableWithinAt
  obtain ⟨_,_,hd⟩ := Term.derivative S.cont (S.terms 0) h
  exact (hd t ⟨h',ht⟩).differentiableAt.differentiableWithinAt

include S in
theorem smooth : ContDiffOn ℝ ∞ F (Iio b) := by
  have hh (n m : ℕ) : ContDiffOn ℝ n (iteratedDeriv m F) (Iio b) := by
    induction n generalizing m with
    | zero =>
      rw [Nat.cast_zero,contDiffOn_zero]
      exact (S.differentiable ((S.iterates m).1 1) (S.iterates m).2).continuousOn
    | succ n ih =>
      rw [Nat.cast_succ,contDiffOn_succ_iff_deriv_of_isOpen isOpen_Iio]
      exact ⟨S.differentiable ((S.iterates m).1 1) (S.iterates m).2,
        fun h => (WithTop.natCast_ne_top n h).elim,by simpa only [iteratedDeriv_succ] using ih (m+1)⟩
  exact contDiffOn_infty.mpr fun n => by simpa only [iteratedDeriv_zero] using hh n 0

include S in
theorem extend : ∃ G : ℝ → E, ContDiff ℝ ∞ G ∧ (∀ t ≤ 0, G t = 0) ∧ G =ᶠ[𝓝 0] F := by
  let χ (t : ℝ) := Real.smoothTransition (2 - (3/b)*t)
  have hc : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul contDiff_id))
  have hb := S.pos
  refine ⟨χ • F,?_,fun t ht => by change χ t • F t = 0; rw [S.vanishes _ ht,smul_zero],?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro t
    by_cases ht : t < b
    · exact hc.contDiffAt.smul (S.smooth.contDiffAt (gt_mem_nhds ht))
    apply (contDiffAt_const (c:=(0:E))).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds (show 2*b/3 < t by linarith)] with u hu
    have h : 2 - (3/b)*u ≤ 0 := by field_simp; linarith
    change χ u • F u = 0
    simp only [χ,Real.smoothTransition.zero_of_nonpos h,zero_smul]
  · filter_upwards [gt_mem_nhds (show 0 < b/3 by positivity)] with u hu
    have h : 1 ≤ 2 - (3/b)*u := by field_simp; linarith
    change χ u • F u = F u
    simp only [χ,Real.smoothTransition.one_of_one_le h,one_smul]

end Solution
end Vol

end Orlicz.Counter
