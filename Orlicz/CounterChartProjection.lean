import Orlicz.CounterChartCenter

/-! # The three spectral projections in the reflection class -/

noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff NNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical ChristoffelMinkowski.Short
open TauCeti TauCeti.ParabolicSpaceTime
open ParabolicCurvature.Analysis

namespace Orlicz.Counter.Time

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000

attribute [local instance] derivativesGroup derivativesSpace bilinearGroup bilinearSpace
  dualGroup dualSpace derivativesFinite

variable {α : ℝ≥0} {ε : ℝ} {p : ℝ × ℝ} {b : Space 2 α} {w : Ambient 2 → ℝ}

namespace Chart

def expanding (α : ℝ≥0) (ε : ℝ) (p : ℝ × ℝ) : Space 2 α →L[ℝ] Space 2 α :=
  (positive α ε p).smulRight (lift α ε p)

def neutral (α : ℝ≥0) (ε : ℝ) (p : ℝ × ℝ) : Space 2 α →L[ℝ] Space 2 α :=
  (dirs α p).comp (center α ε p)

def P (α : ℝ≥0) (ε : ℝ) (p : ℝ × ℝ) : Space 2 α →L[ℝ] Space 2 α :=
  ContinuousLinearMap.id ℝ _ - neutral α ε p - expanding α ε p

def tangent (α : ℝ≥0) (ε : ℝ) (p : ℝ × ℝ) : Space 2 α →L[ℝ] Coordinates (Space 2 α) :=
  (center α ε p).prod ((positive α ε p).prod (P α ε p))

theorem expanding_apply (ε : ℝ) (p : ℝ × ℝ) (b : Space 2 α) :
    expanding α ε p b = positive α ε p b • lift α ε p := rfl

theorem neutral_apply (ε : ℝ) (p : ℝ × ℝ) (b : Space 2 α) :
    neutral α ε p b = dirs α p (center α ε p b) := rfl

theorem P_apply (ε : ℝ) (p : ℝ × ℝ) (b : Space 2 α) :
    P α ε p b = b - dirs α p (center α ε p b) - positive α ε p b • lift α ε p := rfl

theorem tangent_apply (ε : ℝ) (p : ℝ × ℝ) (b : Space 2 α) :
    tangent α ε p b = (center α ε p b,positive α ε p b,P α ε p b) := rfl

theorem expanding_smooth (α : ℝ≥0) (h : Good ε p) :
    ContDiffAt ℝ ∞ (fun z : ℝ × ℝ × ℝ => expanding α z.1 z.2) (ε,p) := by
  let L := ContinuousLinearMap.smulRightL ℝ ℝ ℝ (Space 2 α) (Space 2 α)
  exact (L.contDiff.contDiffAt.comp (ε,p) (positive_smooth α h.mass_ne)).clm_apply
    (lift_smooth α).contDiffAt

theorem neutral_smooth (α : ℝ≥0) (h : Good ε p) :
    ContDiffAt ℝ ∞ (fun z : ℝ × ℝ × ℝ => neutral α z.1 z.2) (ε,p) :=
  ((dirs_smooth α).comp contDiff_snd).contDiffAt.clm_comp (center_smooth α h)

theorem P_smooth (α : ℝ≥0) (h : Good ε p) :
    ContDiffAt ℝ ∞ (fun z : ℝ × ℝ × ℝ => P α z.1 z.2) (ε,p) :=
  ((contDiffAt_const (c:=ContinuousLinearMap.id ℝ _)).sub (neutral_smooth α h)).sub
    (expanding_smooth α h)

theorem tangent_smooth (α : ℝ≥0) (h : Good ε p) :
    ContDiffAt ℝ ∞ (fun z : ℝ × ℝ × ℝ => tangent α z.1 z.2) (ε,p) :=
  smooth_prod (center_smooth α h) (smooth_prod (positive_smooth α h.mass_ne) (P_smooth α h))

variable (ha : 0 < α) (ha' : α ≤ 1) (hε : Small ε) (h : Good ε p)

include ha ha' h in
theorem expanding_idem (b : Space 2 α) :
    expanding α ε p (expanding α ε p b) = expanding α ε p b := by
  rw [expanding_apply,expanding_apply,map_smul,positive_lift ha ha' h,smul_eq_mul,mul_one]

include ha ha' h in
theorem neutral_idem (b : Space 2 α) :
    neutral α ε p (neutral α ε p b) = neutral α ε p b := by
  rw [neutral_apply,neutral_apply,center_dirs ha ha' h]

include ha ha' hε h

theorem center_P (b : Space 2 α) : center α ε p (P α ε p b) = 0 := by
  rw [P_apply,map_sub,map_sub,map_smul,center_dirs ha ha' h,center_lift ha ha' hε h,
    smul_zero,sub_self,sub_zero]

theorem positive_P (b : Space 2 α) : positive α ε p (P α ε p b) = 0 := by
  rw [P_apply,map_sub,map_sub,map_smul,positive_dirs ha ha' hε,positive_lift ha ha' h,
    smul_eq_mul,mul_one,sub_zero,sub_self]

theorem P_fixed (b : Space 2 α) :
    P α ε p b = b ↔ center α ε p b = 0 ∧ positive α ε p b = 0 := by
  constructor
  · intro hb
    rw [← hb]
    exact ⟨center_P ha ha' hε h b,positive_P ha ha' hε h b⟩
  · rintro ⟨h₁,h₂⟩
    rw [P_apply,h₁,h₂,map_zero,zero_smul,sub_zero,sub_zero]

theorem P_moments (b : Space 2 α) :
    P α ε p b = b ↔ mean α ε b = 0 ∧ ∀ i, moment α ε p i b = 0 := by
  rw [P_fixed ha ha' hε h,center_zero_iff h,positive_apply,mul_eq_zero,
    or_iff_right (inv_ne_zero h.mass_ne),and_comm]

theorem P_idem (b : Space 2 α) : P α ε p (P α ε p b) = P α ε p b :=
  (P_fixed ha ha' hε h _).mpr ⟨center_P ha ha' hε h _,positive_P ha ha' hε h _⟩

theorem P_dirs (q : ℝ × ℝ) : P α ε p (dirs α p q) = 0 := by
  rw [P_apply,positive_dirs ha ha' hε,center_dirs ha ha' h,zero_smul,sub_self,sub_zero]

theorem P_lift : P α ε p (lift α ε p) = 0 := by
  rw [P_apply,center_lift ha ha' hε h,positive_lift ha ha' h,map_zero,one_smul,sub_zero,sub_self]

theorem tangent_seed (β : ℝ) (hw : P α ε p b = b) :
    tangent α ε p (β • lift α ε p + b) = (0,β,b) := by
  obtain ⟨h₁,h₂⟩ := (P_fixed ha ha' hε h b).mp hw
  rw [tangent_apply]
  simp only [map_add,map_smul,center_lift ha ha' hε h,positive_lift ha ha' h,
    P_lift ha ha' hε h,h₁,h₂,hw,smul_zero,smul_eq_mul,mul_one,add_zero,zero_add]

theorem P_fixed_rep (hb : Represents b w) :
    P α ε p b = b ↔ (∫ u, g ε u * w u.val ∂area 2) = 0 ∧
      ∀ i, (∫ u, Counter.weight ε p u * ⟪basis p i,u.val⟫ * w u.val ∂area 2) = 0 := by
  simp_rw [P_moments ha ha' hε h,mean_apply,moment_apply ha ha' h,value_rep hb]

end Chart

end Orlicz.Counter.Time
