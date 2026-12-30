import ParabolicCurvature.Analysis.Ellipticity

/-! # The linear solution operator on a doubled interval -/

noncomputable section

open Set Metric Filter Topology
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

variable {α : ℝ≥0} {T : ℝ} {n : ℕ}


variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

structure Clock (T R : ℝ) where
  act : ℝ → ℝ
  on_slab : MapsTo act (Icc 0 T) (Icc 0 R)
  nonexp : ∀ t s, |act t - act s| ≤ |t - s|

namespace Clock

variable {R : ℝ}

def eval (c : Clock T R) (t : Icc (0:ℝ) T) : Icc (0:ℝ) R := ⟨_,c.on_slab t.prop⟩

def rescale (c : Clock T R) (p : Cyl (Directions n) T) : Cyl (Directions n) R :=
  slabMk p.val.space (c.eval (slabTime p))

theorem lip (c : Clock T R) :
    LipschitzWith 1 (c.rescale (n := n)) := by
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro p q
  rw [NNReal.coe_one,one_mul,slab_dist,slab_dist p q]
  simp only [rescale,space_slabMk,time_slabMk,eval,coe_slabTime]
  exact add_le_add le_rfl (Real.sqrt_le_sqrt (c.nonexp _ _))

def pull (c : Clock T R) : Field n α R V →L[ℝ] Field n α T V :=
  HolderSpace.compLipschitzL _ c.lip

theorem norm_pull (c : Clock T R) :
    ‖c.pull (α:=α) (n:=n) (V:=V)‖ ≤ 1 :=
  HolderSpace.norm_compLipschitzL_le_one _

theorem pull_apply (c : Clock T R) (f : Field n α R V) (x : Directions n) (t : Icc (0:ℝ) T) :
    c.pull f (slabMk x t) = f (slabMk x (c.eval t)) := rfl


def start (_hT : 0 < T) : Clock T (T+T) where
  act t := t
  on_slab _ h := ⟨h.1,by linarith [h.2]⟩
  nonexp _ _ := le_rfl

def finish (_hT : 0 < T) : Clock T (T+T) where
  act t := T + t
  on_slab _ h := ⟨by linarith [h.1],by linarith [h.2]⟩
  nonexp t s := by simp

def first (hT : 0 < T) : Clock (T+T) T where
  act t := min t T
  on_slab _ h := ⟨le_min h.1 hT.le,min_le_right _ _⟩
  nonexp t s := by
    obtain ⟨a,b⟩ := abs_le.mp (le_refl |t-s|)
    rw [abs_le]
    constructor <;>
      simp only [min_def] <;> split_ifs <;> linarith

def last (hT : 0 < T) : Clock (T+T) T where
  act t := max (t-T) 0
  on_slab _ h := ⟨le_max_right _ _,max_le (by linarith [h.2]) hT.le⟩
  nonexp t s := by
    obtain ⟨a,b⟩ := abs_le.mp (le_refl |t-s|)
    rw [abs_le]
    simp only [max_def]
    split_ifs <;> constructor <;> linarith

def endTime (hT : 0 < T) : Clock T T where
  act _ := T
  on_slab _ _ := ⟨hT.le,le_rfl⟩
  nonexp t s := by simp

end Clock

variable {D : Ambient n → Rate n} {W : ParabolicCurvature.Analysis.Response n α T}

theorem rate_field (T : ℝ) (hd : SmoothRate D) (ha : 0 < α) (ha' : α ≤ 1) :
    ∃ B : Jets n α T →L[ℝ] Round n α T, ∀ b p, B b p = D p.val.space.val (b p) := by
  obtain ⟨K,_,H⟩ := static_smooth ha ha' hd
  obtain ⟨F,hF,_⟩ := H T
  refine ⟨(ContinuousLinearMap.id ℝ (Rate n)).compHolder₂ F,fun b p => ?_⟩
  rw [ContinuousLinearMap.compHolder₂_apply,hF]
  rfl

theorem joined_derivative {u v : ℝ → ℝ} {t d : ℝ} (hT : 0 < T) (ht : t ∈ Icc 0 (T+T))
    (hv : v 0 = 0)
    (h₁ : t ≤ T → HasDerivWithinAt u d (Icc 0 T) t)
    (h₂ : T ≤ t → HasDerivWithinAt v d (Icc 0 T) (t-T)) :
    HasDerivWithinAt (fun s => u (min s T) + v (max (s-T) 0)) d (Icc 0 (T+T)) t := by
  have ha (hh : t ≤ T) : HasDerivWithinAt (fun s => u (min s T) + v (max (s-T) 0))
      d (Icc 0 T) t := by
    have e (s : ℝ) (hs : s ≤ T) : u (min s T) + v (max (s-T) 0) = u s := by
      rw [min_eq_left hs,max_eq_right (sub_nonpos.mpr hs),hv,add_zero]
    exact (h₁ hh).congr (fun s hs => e s hs.2) (e t hh)
  have hb (hh : T ≤ t) : HasDerivWithinAt (fun s => u (min s T) + v (max (s-T) 0))
      d (Icc T (T+T)) t := by
    have e (s : ℝ) (hs : T ≤ s) : u (min s T) + v (max (s-T) 0) = u T + v (s-T) := by
      rw [min_eq_right hs,max_eq_left (sub_nonneg.mpr hs)]
    have hc := (h₂ hh).comp t (((hasDerivAt_id' t).sub_const T).hasDerivWithinAt)
      (show MapsTo (fun s => s-T) (Icc T (T+T)) (Icc 0 T) from fun s hs =>
        ⟨sub_nonneg.mpr hs.1, by linarith [hs.2]⟩)
    rw [mul_one] at hc
    exact (hc.const_add (u T)).congr (fun s hs => e s hs.1) (e t hh)
  rcases lt_trichotomy t T with ht'|rfl|ht'
  · apply (ha ht'.le).mono_of_mem_nhdsWithin
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    exact ⟨Iio T,Iio_mem_nhds ht',fun _ hq => ⟨hq.2.1,le_of_lt hq.1⟩⟩
  · rw [← Icc_union_Icc_eq_Icc hT.le (le_add_of_nonneg_right hT.le)]
    exact (ha le_rfl).union (hb le_rfl)
  · apply (hb ht'.le).mono_of_mem_nhdsWithin
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    exact ⟨Ioi T,Ioi_mem_nhds ht',fun _ hq => ⟨(show T < _ from hq.1).le,hq.2.2⟩⟩

theorem double_solver (hT : 0 < T) (hW : LinearSolves D W)
    {B : Jets n α T →L[ℝ] Round n α T} (hB : ∀ b p, B b p = D p.val.space.val (b p)) :
    ∃ V : ParabolicCurvature.Analysis.Response n α (T+T), LinearSolves D V := by
  let L : Round n α (T+T) →L[ℝ] Jets n α T := W.comp (Clock.start hT).pull
  let C := (Clock.endTime hT).pull.comp L
  let M := (Clock.finish hT).pull + B.comp C
  let J := (Clock.first hT).pull.comp L + (Clock.last hT).pull.comp (W.comp M)
  refine ⟨J,⟨fun f => ?_⟩⟩
  obtain ⟨u,hu,hu',hu''⟩ := hW.solve ((Clock.start hT).pull f)
  obtain ⟨v,hv,hv',hv''⟩ := hW.solve (M f)
  let y (t : ℝ) (x : Ambient n) := u (min t T) x + v (max (t-T) 0) x
  refine ⟨y,?_,fun t => (hu' _).add (hv' _),?_⟩
  · funext x
    simp [y,hu,hv,hT.le]
  intro x t
  have he : delta (y t) x.val = delta (u (min (t:ℝ) T)) x.val +
      delta (v (max ((t:ℝ)-T) 0)) x.val :=
    delta_add (hu' _).contDiffAt (hv' _).contDiffAt
  refine ⟨?_,joined_derivative (u:=fun s => u s x.val) (v:=fun s => v s x.val)
    hT t.prop (congrFun hv x.val) ?_ ?_⟩
  · rw [he]
    change ((Clock.first hT).pull (L f) + (Clock.last hT).pull (W (M f))) (slabMk x t) = _
    rw [HolderSpace.add_apply,Clock.pull_apply,Clock.pull_apply]
    exact congrArg₂ (· + ·) (hu'' x ((Clock.first hT).eval t)).1
      (hv'' x ((Clock.last hT).eval t)).1
  · intro ht
    have dh := (hu'' x ⟨t,t.prop.1,ht⟩).2
    have hzero : delta (v 0) x.val = 0 := by
      have hh := delta_add (x:=x.val) (hv' 0).contDiffAt (hv' 0).contDiffAt
      rw [show (fun y => v 0 y + v 0 y) = v 0 by rw [hv]; ext; simp] at hh
      exact add_left_cancel (hh.symm.trans (add_zero _).symm)
    rw [he,min_eq_left ht,max_eq_right (sub_nonpos.mpr ht),hzero,add_zero]
    exact dh
  · intro ht
    let s : Icc (0:ℝ) T := ⟨(t:ℝ)-T,sub_nonneg.mpr ht, by linarith [t.prop.2]⟩
    have dh := (hv'' x s).2
    have hh : (Clock.finish hT).eval s = t :=
      Subtype.ext (add_sub_cancel _ _)
    have hlast : C f (slabMk x s) = delta (u T) x.val := by
      rw [show C f = (Clock.endTime hT).pull (L f) from rfl, Clock.pull_apply]
      exact (hu'' x ((Clock.endTime hT).eval s)).1
    have hm : M f (slabMk x s) = f (slabMk x t) + D x.val (delta (u T) x.val) := by
      change ((Clock.finish hT).pull f + B (C f)) (slabMk x s) = _
      rw [HolderSpace.add_apply,Clock.pull_apply,hh,hB,hlast]
      rfl
    rw [hm] at dh
    rw [he,min_eq_right ht,max_eq_left (sub_nonneg.mpr ht),map_add]
    exact dh.congr_deriv (by rw [add_comm _ (D x.val (delta (u T) x.val)),← add_assoc,add_comm _ (D x.val (delta (u T) x.val))])

/-- A Schauder solution operator on an arbitrary fixed finite cylinder.
The bound may depend on the given final time. -/
theorem finite_solver (hT : 0 < T) (hd : SmoothRate D) (he : Elliptic D)
    (hα : 0 < α) (hα₁ : α < 1) :
    ∃ W : ParabolicCurvature.Analysis.Response n α T, LinearSolves D W := by
  obtain ⟨τ,K,hτ,_,h⟩ := linear_solver hd he hα hα₁
  have hh (k : ℕ) (s : ℝ) (hs : 0 < s) (h' : s ≤ 2^k * τ) :
      ∃ V : ParabolicCurvature.Analysis.Response n α s, LinearSolves D V := by
    induction k generalizing s with
    | zero =>
      rw [pow_zero,one_mul] at h'
      obtain ⟨V,_,hV⟩ := h hs h'
      exact ⟨V,hV⟩
    | succ k ih =>
      rw [pow_succ] at h'
      have h₀ : 0 < s/2 := by positivity
      obtain ⟨V,hV⟩ := ih (s/2) h₀ (by linarith)
      obtain ⟨B,hB⟩ := rate_field (s/2) hd hα hα₁.le
      have hj := double_solver h₀ hV hB
      rw [show s/2+s/2=s by ring] at hj
      exact hj
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (T/τ) (by norm_num : (1:ℝ)<2)
  exact hh k T hT ((div_lt_iff₀ hτ).mp hk).le

end Orlicz.Counter.Time
