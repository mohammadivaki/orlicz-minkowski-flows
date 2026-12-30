import Orlicz.CounterChartImplicit

/-! # Local coordinates given by the translations and spectral projections -/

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

def write (α : ℝ≥0) (ε : ℝ) (s : Coordinates (Space 2 α)) : Space 2 α :=
  lift α ε s.1 + (s.2.1 • lift α ε s.1 + s.2.2)

theorem write_smooth (α : ℝ≥0) :
    ContDiff ℝ ∞ (fun z : ℝ × Coordinates (Space 2 α) => write α z.1 z.2) := by
  have hc : ContDiff ℝ ∞ (fun z : ℝ × Coordinates (Space 2 α) => lift α z.1 z.2.1) :=
    (lift_smooth α).comp (f:=fun z : ℝ × Coordinates (Space 2 α) => (z.1,z.2.1)) (contDiff_fst.prodMk contDiff_snd.fst)
  exact hc.add ((contDiff_snd.snd.fst.smul hc).add contDiff_snd.snd.snd)

variable {δ : ℝ}

namespace Implicit

variable (C : Implicit α δ)

def read (ε : ℝ) (v : Space 2 α) : Coordinates (Space 2 α) :=
  let p := C.param (ε,v)
  let b := v - lift α ε p
  (p,positive α ε p b,P α ε p b)

def chart (ε : ℝ) (p : ℝ × ℝ) (b : Space 2 α) : Coordinates (Space 2 α) :=
  C.read ε (lift α ε p + b)

def Local (z : Data α) : Prop :=
  ContDiffAt ℝ 2 C.param z ∧ Good z.1 (C.param z) ∧
  (∀ᶠ w in 𝓝 z, equation α (w,C.param w) = 0)

def Valid (ε : ℝ) (p : ℝ × ℝ) : Prop :=
  C.Local (seed α ε p) ∧ C.param (seed α ε p) = p

theorem near (hδ : Small δ) : ∀ᶠ z in 𝓝 (seed α δ 0), C.Local z := by
  have hc : ContinuousAt (fun z => (z.1,C.param z)) (seed α δ 0) :=
    continuousAt_fst.prodMk C.smooth.continuousAt
  have hg : Good (seed α δ 0).1 (C.param (seed α δ 0)) := by
    rw [C.at_seed]
    exact good_origin hδ
  filter_upwards [(C.smooth.of_le (m:=2) (by simp)).eventually (by simp),hc.eventually hg.near,
    eventually_eventually_nhds.mpr C.solves] with z hz h₁ h₂
  exact ⟨hz,h₁,h₂⟩

theorem valid (hδ : Small δ) : ∀ᶠ z : ℝ × ℝ × ℝ in 𝓝 (δ,0), C.Valid z.1 z.2 := by
  have hc : Continuous (fun z : ℝ × ℝ × ℝ => seed α z.1 z.2) :=
    continuous_fst.prodMk (lift_smooth α).continuous
  filter_upwards [(hc.tendsto (δ,0)).eventually (C.near hδ),
    ((hc.prodMk continuous_snd).tendsto (δ,0)).eventually C.unique] with z hz hu
  exact ⟨hz,hu (equation_self _ _ _)⟩

variable {C}

theorem Valid.good (h : C.Valid ε p) : Good ε p := by
  have hh := h.1.2.1
  rw [h.2] at hh
  exact hh

theorem Local.read_smooth {z : Data α} (h : C.Local z) :
    ContDiffAt ℝ 2 (fun z : Data α => C.read z.1 z.2) z := by
  let q := fun w : Data α => (w.1,C.param w)
  have hc : ContDiffAt ℝ 2 q z := contDiffAt_fst.prodMk h.1
  have hb : ContDiffAt ℝ 2 (fun w : Data α => w.2 - lift α w.1 (C.param w)) z :=
    contDiffAt_snd.sub (((lift_smooth α).of_le (m:=2) (by simp)).contDiffAt.comp (f:=q) z hc)
  have hu : ContDiffAt ℝ 2 (fun w : Data α => positive α w.1 (C.param w)) z :=
    ((positive_smooth α h.2.1.mass_ne).of_le (m:=2) (by simp)).comp (f:=q) z hc
  have hv : ContDiffAt ℝ 2 (fun w : Data α => P α w.1 (C.param w)) z :=
    ((P_smooth α h.2.1).of_le (m:=2) (by simp)).comp (f:=q) z hc
  unfold read
  exact h.1.prodMk ((hu.clm_apply hb).prodMk (hv.clm_apply hb))

theorem Local.eq {z : Data α} (h : C.Local z) :
    center α z.1 (C.param z) (z.2 - lift α z.1 (C.param z)) = 0 := by
  rw [← neg_sub,map_neg]
  exact neg_eq_zero.mpr h.2.2.self_of_nhds

theorem Local.recover {z : Data α} (h : C.Local z) :
    write α z.1 (C.read z.1 z.2) = z.2 := by
  change lift α z.1 (C.param z) +
    (positive α z.1 (C.param z) (z.2 - lift α z.1 (C.param z)) • lift α z.1 (C.param z) +
    P α z.1 (C.param z) (z.2 - lift α z.1 (C.param z))) = _
  rw [P_apply,h.eq,map_zero]
  abel

theorem Local.fixed {z : Data α} (h : C.Local z) (ha : 0 < α) (ha' : α ≤ 1) (hz : Small z.1) :
    P α z.1 (C.read z.1 z.2).1 (C.read z.1 z.2).2.2 = (C.read z.1 z.2).2.2 :=
  P_idem ha ha' hz h.2.1 _

theorem Valid.read_lift (h : C.Valid ε p) : C.read ε (lift α ε p) = (p,0,0) := by
  have he : C.param (ε,lift α ε p) = p := h.2
  simp [read,he]

theorem Valid.chart_zero (h : C.Valid ε p) : C.chart ε p 0 = (p,0,0) := by
  rw [chart,add_zero,h.read_lift]

theorem read_after_write (C : Implicit α δ) (ha : 0 < α) (ha' : α ≤ 1) (hδ : Small δ) :
    ∀ᶠ z : ℝ × Coordinates (Space 2 α) in 𝓝 (δ,0), Small z.1 →
      P α z.1 z.2.1 z.2.2.2 = z.2.2.2 → C.read z.1 (write α z.1 z.2) = z.2 := by
  have hc : Continuous (fun z : ℝ × Coordinates (Space 2 α) =>
      ((z.1,write α z.1 z.2),z.2.1)) :=
    (continuous_fst.prodMk (write_smooth α).continuous).prodMk continuous_snd.fst
  have hz : write α δ 0 = lift α δ 0 := by simp [write]
  have ht := hc.tendsto (δ,0)
  rw [hz] at ht
  filter_upwards [ht.eventually C.unique,
    ((continuous_fst.prodMk continuous_snd.fst).tendsto
      (δ,(0:Coordinates (Space 2 α)))).eventually (good_origin hδ).near] with z hu hg hε hw
  obtain ⟨ε,p,β,b⟩ := z
  change Good ε p at hg
  change P α ε p b = b at hw
  have hh := (P_fixed ha ha' hε hg b).mp hw
  have he : C.param (ε,write α ε (p,β,b)) = p := by
    apply hu
    change center α ε p (lift α ε p - (lift α ε p + (β • lift α ε p + b))) = 0
    simp [map_add,map_smul,center_lift ha ha' hε hg,hh.1]
  change C.read ε (write α ε (p,β,b)) = _
  unfold read
  simp only [he]
  simp [write,positive_lift ha ha' hg,
    P_lift ha ha' hε hg,hw,hh.2]

end Implicit

end Chart

end Orlicz.Counter.Time
