import Orlicz.CounterVolRegular

/-! # Inverting the differentiated two-cap system

The derivative is prescribed first. One integration constant is fixed
by the zero limit of every component at the origin.
-/

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Orlicz.Counter

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 650000

namespace Vol

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {b d x : ℝ} {j : ℕ} {F : ℝ → E} {L M : Phase × ℝ → Op E} {H : Phase → E}

theorem sub_box (hd : d ≤ b) : box d ⊆ box b :=
  Set.prod_mono (Icc_subset_Icc_right hd) Subset.rfl

theorem sub_prism (hd : d ≤ b) : prism d ⊆ prism b :=
  Set.prod_mono (sub_box hd) (Icc_subset_Icc_right hd)

def Invertible (b : ℝ) (L : Phase × ℝ → Op E) : Prop :=
  ∀ p ∈ box b, (L (p,p.1)).IsInvertible

def TraceEq (b : ℝ) (L M : Phase × ℝ → Op E) : Prop :=
  ∀ p ∈ box b, ∀ s ∈ Icc 0 p.1, L (p,s) = M (p,s)

def response (L : Phase × ℝ → Op E) (F : ℝ → E) (x : ℝ) : E :=
  ∫ s in (0:ℝ)..x, L (phase x,s) (F s)

def prescribes (b : ℝ) (L : Phase × ℝ → Op E) (F : ℝ → E) (H : Phase → E) : Prop :=
  ∀ x ∈ Ioo 0 b, HasDerivAt (response L F) (err 6 x • H (phase x)) x

def diagInv (L : Phase × ℝ → Op E) (p : Phase) := (L (p,p.1)).inverse

theorem inv_smooth (hL : Kernel b j L) (hi : Invertible b L) :
    Smooth b j (diagInv L) :=
  fun p hp => (hi _ hp).contDiffAt_map_inverse.comp (f:=fun p => L (p,p.1)) p
    (along_diag hL p hp)

theorem response_deriv (hL : Kernel b (j+1) L) (hF : ContinuousOn F (Ico 0 b))
    (hx : x ∈ Ioo 0 b) : HasDerivAt (response L F)
      (x⁻¹ • response (diffK L) F x + L (phase x,x) (F x)) x := by
  apply (action_deriv (along_cont hL) (dAlong_cont hL)
      (fun _ ht _ hs => diffK_deriv hL ht hs) hF hx).congr_deriv
  unfold response
  rw [← intervalIntegral.integral_smul]
  rfl

omit [CompleteSpace E] in
theorem prescribes.transfer (h : prescribes b L F H) (hM : TraceEq b M L) :
    prescribes b M F H := by
  intro t ht
  apply (h t ht).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hx.1.le]
  intro s hs
  exact congrArg (fun A : Op E => A (F s)) (hM _ (phase_mem hx) s hs)

theorem term_of_prescribes (hL : Kernel b (j+1) L) (hi : Invertible b L)
    (hH : Smooth b j H) (hF : ContinuousOn F (Ico 0 b)) (hd : prescribes b L F H) :
    Term b F j F := by
  have ha := ((Term.source (F:=F) hH).inv_pow 6).add
    ((Term.conv (diffK_smooth hL)).inv.const_smul (-1))
  apply (ha.op (inv_smooth (j:=j) (fun p hp => (hL p hp).of_le (by simp)) hi)).congr
  intro x hx
  have he := (response_deriv hL hF hx).unique (hd x hx)
  change diagInv L (phase x)
    ((x⁻¹^6) • eta x • H (phase x) + (-1:ℝ) • x⁻¹ • response (diffK L) F x) = _
  rw [smul_smul,mul_comm _ (eta x),← show err 6 x = eta x * x⁻¹^6 from rfl,← he,
    neg_one_smul,add_comm (_ + _),← add_assoc,neg_add_cancel,zero_add]
  exact (hi _ (phase_mem hx)).inverse_apply_self _

def feedback (L : Phase × ℝ → Op E) (p : Phase × ℝ) :=
  -((diagInv L p.1).comp (diffK L p))

theorem feedback_smooth (hL : Kernel b (j+1) L) (hi : Invertible b L) :
    Kernel b j (feedback L) :=
  fun p hp => (((inv_smooth (j:=j) (fun z hz => (hL z hz).of_le (by simp)) hi
    p.1 hp.1).comp p contDiffAt_fst).clm_comp (diffK_smooth hL p hp)).neg

theorem forward (hL : Kernel b (j+1) L) (hi : Invertible b L)
    (hF : ContinuousOn F (Ico 0 b))
    (he : ∀ t ∈ Ioo 0 b, F t = err 6 t • diagInv L (phase t) (H (phase t)) +
      t⁻¹ • response (feedback L) F t) : prescribes b L F H := by
  intro x hx
  let A := diagInv L (phase x)
  have hh : response (feedback L) F x = -(A (response (diffK L) F x)) := by
    have hc := (along_cont (diffK_smooth hL)).uncurry_left x hx
    have hj : IntervalIntegrable (fun s => diffK L (phase x,s) (F s)) volume 0 x := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hx.1.le]
      exact (hc.clm_apply hF).mono (Icc_subset_Ico_right hx.2)
    unfold response
    rw [← A.intervalIntegral_comp_comm hj,← intervalIntegral.integral_neg]
    rfl
  have ha (v : E) : L (phase x,x) (diagInv L (phase x) v) = v :=
    (hi _ (phase_mem hx)).self_apply_inverse _
  apply (response_deriv hL hF hx).congr_deriv
  rw [he _ hx,hh]
  unfold A
  rw [map_add,map_smul,ha,map_smul,map_neg,ha,smul_neg,add_comm _ (-_),← add_assoc,
    add_neg_cancel,zero_add]

end Vol

end Orlicz.Counter
