import Orlicz.CounterVolFixed

/-! # The oscillating variable in the Volterra equation

We regard the sine and cosine of log x as independent variables in a
compact box. Differentiation along the curve then costs a factor x⁻¹.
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

abbrev Phase := ℝ × ℝ × ℝ

def box (b : ℝ) : Set Phase := Icc 0 b ×ˢ Icc (-1) 1 ×ˢ Icc (-1) 1
def prism (b : ℝ) := box b ×ˢ Icc 0 b

theorem box_compact (b : ℝ) : IsCompact (box b) := isCompact_Icc.prod
  (isCompact_Icc.prod isCompact_Icc)

theorem prism_compact (b : ℝ) : IsCompact (prism b) := (box_compact b).prod isCompact_Icc

def phase (x : ℝ) : Phase := (x,Real.sin (Real.log x),Real.cos (Real.log x))
def tangent (p : Phase) : Phase := (p.1,p.2.2,-p.2.1)

theorem phase_mem (hx : x ∈ Ioo 0 b) : phase x ∈ box b :=
  ⟨Ioo_subset_Icc_self hx,Real.sin_mem_Icc _,Real.cos_mem_Icc _⟩

theorem phase_der (hx : 0 < x) : HasDerivAt phase (x⁻¹ • tangent (phase x)) x := by
  have h := Real.hasDerivAt_log hx.ne'
  apply ((hasDerivAt_id' x).prodMk (h.sin.prodMk h.cos)).congr_deriv
  simp [phase,tangent,Prod.smul_mk,hx.ne',mul_comm]

theorem tangent_smooth : ContDiff ℝ ∞ tangent :=
  contDiff_fst.prodMk (contDiff_snd.snd.prodMk contDiff_snd.fst.neg)

abbrev Smooth (b : ℝ) (j : ℕ) (A : Phase → E) :=
  ∀ p ∈ box b, ContDiffAt ℝ j A p
abbrev Kernel (b : ℝ) (j : ℕ) (Q : Phase × ℝ → E) :=
  ∀ p ∈ prism b, ContDiffAt ℝ j Q p

def diff (A : Phase → E) (p : Phase) := fderiv ℝ A p (tangent p)
def diffK (Q : Phase × ℝ → E) (p : Phase × ℝ) := fderiv ℝ Q p (tangent p.1,0)

variable {Q : Phase × ℝ → E} {A : Phase → E}

theorem diff_smooth (h : Smooth b (j+1) A) : Smooth b j (diff A) :=
  fun p hp => ((h p hp).fderiv_right (by simp)).clm_apply
    (tangent_smooth.contDiffAt.of_le (by simp))

theorem diffK_smooth (h : Kernel b (j+1) Q) : Kernel b j (diffK Q) :=
  fun p hp => ((h p hp).fderiv_right (by simp)).clm_apply
    (((tangent_smooth.comp contDiff_fst).contDiffAt.of_le (by simp)).prodMk contDiffAt_const)

theorem diff_deriv (h : Smooth b (j+1) A) (hx : x ∈ Ioo 0 b) :
    HasDerivAt (fun t => A (phase t)) (x⁻¹ • diff A (phase x)) x := by
  have hd := (h _ (phase_mem hx)).differentiableAt (by simp)
  apply (hd.hasFDerivAt.comp_hasDerivAt x (phase_der hx.1)).congr_deriv
  exact map_smul _ _ _

theorem diffK_deriv (h : Kernel b (j+1) Q) (hx : x ∈ Ioo 0 b) {s : ℝ} (hs : s ∈ Ico 0 b) :
    HasDerivAt (fun t => Q (phase t,s)) (x⁻¹ • diffK Q (phase x,s)) x := by
  have hd := (h (phase x,s) ⟨phase_mem hx,Ico_subset_Icc_self hs⟩).differentiableAt (by simp)
  apply (hd.hasFDerivAt.comp_hasDerivAt (f:=fun t => (phase t,s)) x
    ((phase_der hx.1).prodMk (hasDerivAt_const _ s))).congr_deriv
  rw [diffK,← map_smul]
  simp only [Prod.smul_mk,smul_zero]

def along (Q : Phase × ℝ → E) (x s : ℝ) := Q (phase x,s)
def dAlong (Q : Phase × ℝ → E) (x s : ℝ) := x⁻¹ • diffK Q (phase x,s)

theorem along_cont (h : Kernel b j Q) : ContinuousOn (along Q).uncurry (rect b) := by
  intro p hp
  exact ((h _ ⟨phase_mem hp.1,Ico_subset_Icc_self hp.2⟩).continuousAt.comp
    (f:=fun p : ℝ × ℝ => (phase p.1,p.2)) (((phase_der hp.1.1).continuousAt.comp
      continuousAt_fst).prodMk_nhds continuousAt_snd)).continuousWithinAt

theorem dAlong_cont (h : Kernel b (j+1) Q) : ContinuousOn (dAlong Q).uncurry (rect b) :=
  (continuousOn_fst.inv₀ (s:=rect b) (fun _ hp => hp.1.1.ne')).smul (along_cont (diffK_smooth h))

theorem along_diag (h : Kernel b j Q) : Smooth b j (fun p => Q (p,p.1)) := by
  intro p hp
  exact (h _ ⟨hp,hp.1⟩).comp (f:=fun q : Phase => (q,q.1)) p
    (contDiffAt_id.prodMk contDiffAt_fst)

theorem kernel_bound (h : Kernel b j Q) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ x ∈ Ioo 0 b, ∀ s ∈ Ico 0 b, ‖along Q x s‖ ≤ C := by
  obtain ⟨C,hC⟩ := (prism_compact b).exists_bound_of_continuousOn
    (f:=Q) (fun p hp => (h _ hp).continuousAt.continuousWithinAt)
  exact ⟨max C 0,le_max_right _ _,fun _ hx _ hs =>
    (hC _ ⟨phase_mem hx,Ico_subset_Icc_self hs⟩).trans (le_max_left _ _)⟩

theorem smooth_bound (h : Smooth b j A) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ x ∈ Ioo 0 b, ‖A (phase x)‖ ≤ C := by
  obtain ⟨C,hC⟩ := (box_compact b).exists_bound_of_continuousOn
    (f:=A) (fun p hp => (h _ hp).continuousAt.continuousWithinAt)
  exact ⟨max C 0,le_max_right _ _,fun _ hx =>
    (hC _ (phase_mem hx)).trans (le_max_left _ _)⟩

end Vol

end Orlicz.Counter
