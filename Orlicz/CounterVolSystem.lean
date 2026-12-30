import Orlicz.CounterVolInversion

/-! # Solvability and smooth flatness of a Volterra system -/

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Orlicz.Counter

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 650000

namespace Vol

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {b d x : ℝ} {j : ℕ} {F : ℝ → E} {L M : Phase × ℝ → Op E} {H : Phase → E}

theorem choose_interval {C : ℝ} (hb : 0 < b) :
    ∃ d : ℝ, 0 < d ∧ d < b ∧ d ≤ 1 ∧ C*d^4 ≤ 1/2 := by
  have hh : Continuous (fun t : ℝ => C*t^4) := by fun_prop
  have ht := (hh.continuousWithinAt (x:=0) (s:=Ioi 0)).eventually
    (gt_mem_nhds (show C*(0:ℝ)^4 < 1/2 by norm_num))
  obtain ⟨d,hd,h⟩ := ((eventually_mem_set.mpr
    (Ioo_mem_nhdsGT (lt_min hb zero_lt_one))).and ht).exists
  exact ⟨d,hd.1,(lt_min_iff.mp hd.2).1,(lt_min_iff.mp hd.2).2.le,h.le⟩

omit [CompleteSpace E] in
theorem invertible_transfer (hi : Invertible b L) (he : TraceEq b M L) :
    Invertible b M := by
  intro p hp
  rw [he p hp _ ⟨le_rfl.trans hp.1.1,le_rfl⟩]
  exact hi _ hp

/-- Only the values on the triangle enter the equation.
For differentiating k times smooth extensions to order k+1 suffice. -/
theorem system (hb : 0 < b) (hi : Invertible b L)
    (hH : ∀ j, Smooth b j H)
    (hL : ∀ j, ∃ M, Kernel b j M ∧ TraceEq b M L) :
    ∃ (d : ℝ) (F : ℝ → E), d < b ∧ Solution d F ∧ prescribes d L F H := by
  obtain ⟨M,hM,he⟩ := hL 2
  have hI := invertible_transfer hi he
  let A (p : Phase) := diagInv M p (H p)
  let Q := feedback M
  have hA : Smooth b 2 A := fun p hp => (inv_smooth hM hI _ hp).clm_apply (hH 2 p hp)
  have hQ : Kernel b (0+1) Q := feedback_smooth hM hI
  obtain ⟨C,hc,hC⟩ := smooth_bound hA
  obtain ⟨P,hp,hP⟩ := kernel_bound hQ
  obtain ⟨d,hd,hdb,hd',hs⟩ := choose_interval (C:=max C P) hb
  have hh : Kernel d (0+1) Q := fun p h => hQ p (sub_prism hdb.le h)
  have ha : ContinuousOn (fun x => A (phase x)) (Ioo 0 d) := fun x hx =>
    ((hA _ (sub_box hdb.le (phase_mem hx))).continuousAt.comp
      (phase_der hx.1).continuousAt).continuousWithinAt
  obtain ⟨F,D,hD,hz,hF,hf,h⟩ :=
    solve hd' (hc.trans (le_max_left _ _)) hs ha
      (fun t ht => (hC t (Ioo_subset_Ioo_right hdb.le ht)).trans (le_max_left _ _))
      (along_cont hh) (fun t ht s h' =>
        (hP t (Ioo_subset_Ioo_right hdb.le ht) s ⟨h'.1,h'.2.trans hdb⟩).trans (le_max_right _ _))
      (dAlong_cont hh) (fun _ hx _ hu => diffK_deriv hh hx hu)
  have hm : prescribes d M F H :=
    forward (j:=1) (fun p hh => hM p (sub_prism hdb.le hh))
      (fun p hh => hI p (sub_box hdb.le hh)) hF h
  have hr : prescribes d L F H :=
    hm.transfer fun p h s hs => (he p (sub_box hdb.le h) s hs).symm
  refine ⟨d,F,hdb,⟨hd,hd',hz,hF,⟨D,hD,hf⟩,fun j => ?_⟩,hr⟩
  obtain ⟨N,hN,hN'⟩ := hL (j+1)
  have he' : TraceEq d N L := fun p h => hN' p (sub_box hdb.le h)
  exact term_of_prescribes (j:=j) (fun p h => hN p (sub_prism hdb.le h))
    (invertible_transfer (fun p h => hi p (sub_box hdb.le h)) he')
    (fun p h => hH j p (sub_box hdb.le h)) hF (hr.transfer he')

end Vol

end Orlicz.Counter
