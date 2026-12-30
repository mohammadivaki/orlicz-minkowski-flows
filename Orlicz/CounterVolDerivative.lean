import Orlicz.CounterVolTerms

/-! # Differentiating a Volterra term -/

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Orlicz.Counter

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 650000

namespace Vol

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b x : ℝ} {j : ℕ} {F f g : ℝ → E}

variable [CompleteSpace E]

theorem Term.derivative (hF : ContinuousOn F (Ico 0 b)) (hf : Term b F j F)
    (h : Term b F (j+1) f) :
    ∃ g, Term b F j g ∧ ∀ t ∈ Ioo 0 b, HasDerivAt f (g t) t := by
  induction h with
  | @source A h =>
    refine ⟨_,(source (diff_smooth h)).inv.add (((source h).lower.inv_pow 5).const_smul 4),
      fun t ht => ?_⟩
    apply ((eta_deriv ht.1).smul (diff_deriv h ht)).congr_deriv
    simp only [smul_smul]
    ring_nf
  | @conv Q h =>
    refine ⟨_,(conv (diffK_smooth h)).inv.add (hf.op (along_diag (Q:=Q)
      (fun p hp => (h _ hp).of_le (by simp)))),fun t ht => ?_⟩
    have H := action_deriv (along_cont h) (dAlong_cont h)
      (fun _ hx _ hs => diffK_deriv h hx hs) hF ht
    apply H.congr_deriv
    dsimp only [dAlong,along]
    rw [← intervalIntegral.integral_smul]
    rfl
  | add _ _ h k =>
    obtain ⟨g,hg,hg'⟩ := h
    obtain ⟨l,hl,hl'⟩ := k
    exact ⟨_,hg.add hl,fun t ht => (hg' _ ht).add (hl' _ ht)⟩
  | inv h ih =>
    obtain ⟨g,hg,hg'⟩ := ih
    refine ⟨_,hg.inv.add ((h.lower.inv_pow 2).const_smul (-1)),fun t ht => ?_⟩
    apply ((hasDerivAt_inv ht.1.ne').smul (hg' _ ht)).congr_deriv
    simp only [_root_.inv_pow,neg_smul,one_smul]
  | @op f A h k ih =>
    obtain ⟨g,hg,hg'⟩ := ih
    refine ⟨_,(h.lower.op (diff_smooth k)).inv.add (hg.op (A:=A)
      (fun p hp => (k _ hp).of_le (by simp))),fun t ht => ?_⟩
    apply ((diff_deriv k ht).clm_apply (hg' _ ht)).congr_deriv
    rfl
  | congr _ he ih =>
    obtain ⟨g,hg,hg'⟩ := ih
    refine ⟨g,hg,fun t ht => (hg' _ ht).congr_of_eventuallyEq ?_⟩
    exact (eventually_mem_set.mpr (isOpen_Ioo.mem_nhds ht)).mono fun _ hz => (he hz).symm

theorem Term.deriv_term (hF : ContinuousOn F (Ico 0 b)) (hf : Term b F j F)
    (h : Term b F (j+1) f) : Term b F j (deriv f) := by
  obtain ⟨g,hg,hd⟩ := Term.derivative hF hf h
  exact hg.congr fun _ ht => (hd _ ht).deriv.symm

end Vol

end Orlicz.Counter
