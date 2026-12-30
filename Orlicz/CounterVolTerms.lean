import Orlicz.CounterVolPhase

/-! # Derivatives of the solution of the Volterra equation

The integral of a differentiated kernel is again an integral against F.
The endpoint term involves F itself. We replace this endpoint value by
the equation of the second kind. Each step needs one more derivative
of the kernel, so finite order extensions of the kernel suffice.
-/

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Orlicz.Counter

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 650000

namespace Vol

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b x : ℝ} {j : ℕ} {F f g : ℝ → E}

inductive Term (b : ℝ) (F : ℝ → E) (j : ℕ) : (ℝ → E) → Prop
  | source {A : Phase → E} (h : Smooth b j A) :
      Term b F j (fun x => eta x • A (phase x))
  | conv {Q : Phase × ℝ → Op E} (h : Kernel b j Q) :
      Term b F j (fun x => ∫ s in (0:ℝ)..x, Q (phase x,s) (F s))
  | add {f g : ℝ → E} (h : Term b F j f) (k : Term b F j g) : Term b F j (fun x => f x + g x)
  | inv {f : ℝ → E} (h : Term b F j f) : Term b F j (fun x => x⁻¹ • f x)
  | op {f : ℝ → E} {A : Phase → Op E} (h : Term b F j f) (k : Smooth b j A) :
      Term b F j (fun x => A (phase x) (f x))
  | congr {f g : ℝ → E} (h : Term b F j f) (he : EqOn f g (Ioo 0 b)) : Term b F j g

namespace Term

theorem lower (h : Term b F (j+1) f) : Term b F j f := by
  induction h with
  | source h => exact source fun p hp => (h p hp).of_le (by simp)
  | conv h => exact conv fun p hp => (h p hp).of_le (by simp)
  | add _ _ h k => exact h.add k
  | inv _ h => exact h.inv
  | op _ k h => exact h.op fun p hp => (k p hp).of_le (by simp)
  | congr _ he h => exact h.congr he

theorem const_smul (h : Term b F j f) (a : ℝ) : Term b F j (fun x => a • f x) :=
  h.op (A:=fun _ => a • ContinuousLinearMap.id ℝ E) fun _ _ => contDiffAt_const

theorem inv_pow (h : Term b F j f) (m : ℕ) : Term b F j (fun x => x⁻¹ ^ m • f x) := by
  induction m with
  | zero => simpa using h
  | succ m ih => simpa only [pow_succ',mul_smul] using ih.inv

theorem of_equation {A : Phase → E} {Q : Phase × ℝ → Op E} (hA : Smooth b j A)
    (hQ : Kernel b j Q)
    (he : ∀ t ∈ Ioo 0 b, F t =
      err 6 t • A (phase t) + t⁻¹ • ∫ s in (0:ℝ)..t, Q (phase t,s) (F s)) :
    Term b F j F := by
  apply (((source hA).inv_pow 6).add (conv hQ).inv).congr
  intro t ht
  simp only [he _ ht,err,smul_smul,mul_comm _ (eta t)]

theorem growth (hb : b ≤ 1) (hF : ContinuousOn F (Ico 0 b))
    {D : ℝ} (hd : 0 ≤ D) (hf : ∀ t ∈ Ioo 0 b, ‖F t‖ ≤ D * err 6 t)
    (h : Term b F j f) :
    ∃ (C : ℝ) (m : ℕ), 0 ≤ C ∧ ∀ t ∈ Ioo 0 b, ‖f t‖ ≤ C * err m t := by
  induction h with
  | source h =>
    obtain ⟨C,hc,hC⟩ := smooth_bound h
    refine ⟨C,0,hc,fun t ht => ?_⟩
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (eta_pos t),err,pow_zero,mul_one,mul_comm C]
    exact mul_le_mul_of_nonneg_left (hC t ht) (eta_pos t).le
  | @conv Q h =>
    obtain ⟨C,hc,hC⟩ := kernel_bound h
    refine ⟨C*D,1,mul_nonneg hc hd,fun t ht => ?_⟩
    have hs := Icc_subset_Ico_right (b:=0) ht.2
    exact action_le (Q:=along Q) hc hd (((along_cont h).uncurry_left t ht).mono hs)
      (hF.mono hs) (fun s hh => hC _ ht _ (hs (Ioo_subset_Icc_self hh)))
      (fun s hh => hf _ ⟨hh.1,hh.2.trans ht.2⟩) ht.1 (ht.2.le.trans hb)
  | add _ _ ih ik =>
    obtain ⟨C,m,hc,hC⟩ := ih
    obtain ⟨P,n,hp,hP⟩ := ik
    refine ⟨C+P,m+n,add_nonneg hc hp,fun t ht => ?_⟩
    have he (l : ℕ) (hl : l ≤ m+n) : err l t ≤ err (m+n) t := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ ((one_le_inv₀ ht.1).mpr (ht.2.le.trans hb)) hl) (eta_pos t).le
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add
      ((hC _ ht).trans (mul_le_mul_of_nonneg_left (he m (Nat.le_add_right _ _)) hc))
      ((hP _ ht).trans (mul_le_mul_of_nonneg_left (he n (Nat.le_add_left _ _)) hp)))
  | inv _ ih =>
    obtain ⟨C,m,hc,hC⟩ := ih
    refine ⟨C,m+1,hc,fun t ht => ?_⟩
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht.1)]
    refine (mul_le_mul_of_nonneg_left (hC t ht) (inv_pos.mpr ht.1).le).trans_eq ?_
    unfold err
    ring
  | op _ h ih =>
    obtain ⟨C,m,hc,hC⟩ := ih
    obtain ⟨P,hp,hP⟩ := smooth_bound h
    refine ⟨P*C,m,mul_nonneg hp hc,fun t ht => ?_⟩
    rw [mul_assoc]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul (hP _ ht) (hC t ht) (norm_nonneg _) hp)
  | congr _ he ih =>
    obtain ⟨C,m,hc,hC⟩ := ih
    exact ⟨C,m,hc,fun t ht => by rw [← he ht]; exact hC _ ht⟩

end Term
end Vol

end Orlicz.Counter
