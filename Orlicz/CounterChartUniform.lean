import Orlicz.CounterChartTaylor
import Orlicz.CounterChartDifferential

/-! # Uniform first and second order estimates near the translates -/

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

namespace Chart.Implicit

variable {δ : ℝ} {C : Implicit α δ}

def readAll (C : Implicit α δ) (z : Data α) := C.read z.1 z.2

theorem Valid.fderiv (h : C.Valid ε p) (ha : 0 < α) (ha' : α ≤ 1) (hε : Small ε)
    (b : Space 2 α) :
    fderiv ℝ C.readAll (seed α ε p) (0,b) = tangent α ε p b := by
  have hc : DifferentiableAt ℝ C.readAll (seed α ε p) :=
    h.1.read_smooth.differentiableAt (by decide)
  have hd := hc.hasFDerivAt.comp (lift α ε p)
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) ε (lift α ε p))
  have he := hd.unique (h.read_deriv ha ha' hε)
  exact congrArg (fun L : Space 2 α →L[ℝ] Coordinates (Space 2 α) => L b) he

theorem smooth_all (C : Implicit α δ) (hδ : Small δ) :
    ContDiffAt ℝ ∞ C.readAll (seed α δ 0) := by
  let z := seed α δ 0
  let q := fun w : Data α => (w.1,C.param w)
  have hg : Good z.1 (C.param z) := (C.near hδ).self_of_nhds.2.1
  have hc : ContDiffAt ℝ ∞ q z := contDiffAt_fst.prodMk C.smooth
  have hb : ContDiffAt ℝ ∞ (fun w : Data α => w.2 - lift α w.1 (C.param w)) z :=
    contDiffAt_snd.sub ((lift_smooth α).contDiffAt.comp (f:=q) z hc)
  have hu : ContDiffAt ℝ ∞ (fun w : Data α => positive α w.1 (C.param w)) z :=
    (positive_smooth α hg.mass_ne).comp (f:=q) z hc
  have hv : ContDiffAt ℝ ∞ (fun w : Data α => P α w.1 (C.param w)) z :=
    (P_smooth α hg).comp (f:=q) z hc
  unfold readAll read
  exact C.smooth.prodMk ((hu.clm_apply hb).prodMk (hv.clm_apply hb))

theorem derivative_bounds (C : Implicit α δ) (hδ : Small δ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ z in 𝓝 (seed α δ 0),
      ‖fderiv ℝ C.readAll z‖ ≤ K ∧ ‖fderiv ℝ (fderiv ℝ C.readAll) z‖ ≤ K := by
  have h₁ := (C.smooth_all hδ).fderiv_right (m:=∞) (by simp)
  have h₂ := h₁.fderiv_right (m:=∞) (by simp)
  let z := seed α δ 0
  let a := ‖fderiv ℝ C.readAll z‖
  let b := ‖fderiv ℝ (fderiv ℝ C.readAll) z‖
  let K := max 1 (max a b + 1)
  have ha : a < K := lt_of_lt_of_le (lt_add_of_le_of_pos (le_max_left a b) one_pos)
    (le_max_right _ _)
  have hb : b < K := lt_of_lt_of_le (lt_add_of_le_of_pos (le_max_right a b) one_pos)
    (le_max_right _ _)
  refine ⟨K,le_max_left _ _,?_⟩
  filter_upwards [h₁.continuousAt.norm.eventually (gt_mem_nhds ha),
    h₂.continuousAt.norm.eventually (gt_mem_nhds hb)] with _ h h'
  exact ⟨h.le,h'.le⟩

theorem tangent_bound (hδ : Small δ) (α : ℝ≥0) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ z : ℝ × ℝ × ℝ in 𝓝 (δ,0), ‖tangent α z.1 z.2‖ ≤ K := by
  let a := ‖tangent α δ 0‖
  have hc := (tangent_smooth α (good_origin hδ)).continuousAt.norm
  refine ⟨a+1,le_add_of_nonneg_left (norm_nonneg _),?_⟩
  exact (hc.eventually (gt_mem_nhds (show a < a+1 from lt_add_one _))).mono fun _ hz => hz.le

/-- The norm is the maximum of the two parameter errors, the positive
coefficient error and the stable error measured in the spatial Hölder norm. -/
structure Bounds (C : Implicit α δ) (ε : ℝ) (p : ℝ × ℝ) (K r : ℝ) : Prop where
  valid : C.Valid ε p
  tangent_le : ‖tangent α ε p‖ ≤ K
  local_data : ∀ b, ‖b‖ ≤ r → C.Local (ε,lift α ε p + b)
  error : ∀ b, ‖b‖ ≤ r →
    ‖C.chart ε p b - ((p,0,0) + tangent α ε p b)‖ ≤ K * ‖b‖ ^ 2

theorem uniform (C : Implicit α δ) (ha : 0 < α) (ha' : α ≤ 1) (hδ : Small δ) :
    ∃ K r : ℝ, 1 ≤ K ∧ 0 < r ∧
      ∀ᶠ z : ℝ × ℝ × ℝ in 𝓝 (δ,0), Small z.1 → C.Bounds z.1 z.2 K r := by
  obtain ⟨K,r,hK,hr,ht⟩ := uniform_taylor ((C.smooth_all hδ).of_le (m:=2) (by simp))
  obtain ⟨L,_,hL⟩ := tangent_bound hδ α
  obtain ⟨s,hs,hh⟩ := Metric.mem_nhds_iff.mp
    (show {z | C.Local z} ∈ 𝓝 (seed α δ 0) from C.near hδ)
  let t := min r (s/2)
  have ht' : 0 < t := lt_min hr (half_pos hs)
  have hc : Continuous (fun z : ℝ × ℝ × ℝ => seed α z.1 z.2) :=
    continuous_fst.prodMk (lift_smooth α).continuous
  refine ⟨max K L,t,hK.trans (le_max_left _ _),ht',?_⟩
  filter_upwards [C.valid hδ,hL,(hc.tendsto (δ,0)).eventually
    (ball_mem_nhds (seed α δ 0) ht')] with z hv hl hz hε
  obtain ⟨ε,p⟩ := z
  change C.Valid ε p at hv
  change seed α ε p ∈ ball (seed α δ 0) t at hz
  have he (b : Space 2 α) :
      seed α ε p + (0,b) = (ε,lift α ε p + b) := by simp [seed]
  have hn (b : Space 2 α) : ‖((0:ℝ),b)‖ = ‖b‖ := by simp [Prod.norm_def]
  refine ⟨hv,hl.trans (le_max_right _ _),?_,?_⟩
  · intro b hb
    apply hh
    rw [← he,mem_ball]
    apply (dist_triangle _ (seed α ε p) _).trans_lt
    rw [dist_eq_norm,add_sub_cancel_left,hn]
    have h₁ := mem_ball.mp hz
    have h₂ : t ≤ s/2 := min_le_right _ _
    linarith
  · intro b hb
    have h₀ : t ≤ r := min_le_left _ _
    have ha₁ := ht (seed α ε p) (ball_subset_ball h₀ hz) (0,b)
      ((hn b).le.trans (hb.trans h₀))
    rw [he,hv.fderiv ha ha' hε,hn] at ha₁
    change ‖C.chart ε p b - (C.read ε (lift α ε p) + tangent α ε p b)‖ ≤ _ at ha₁
    rw [hv.read_lift] at ha₁
    exact ha₁.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))

end Chart.Implicit

end Orlicz.Counter.Time
