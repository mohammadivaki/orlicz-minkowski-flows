import Orlicz.NormalizedSlab

/-! # Continuation of the normalized support equation

Restart the flow at a time a in the first interval. By uniqueness the supports agree on the overlap. In particular the extension of the first
support remains valid on a neighborhood of the joining time.
-/

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace Orlicz.Nonlocal

variable {n : ℕ} {f : Profile n} {ϕ : ℝ → ℝ} {μ : Measure (Directions n)}
variable {Y Z : ℝ → Surface n} {T U a : ℝ}

theorem Slab.overlap (H : Slab μ f ϕ T Y) (J : Slab μ f ϕ U Z)
    (uniq : Unique μ f ϕ) (ha : a ∈ Ico 0 T) (h : (Y a).K = (Z 0).K)
    {t : ℝ} (ht : a ≤ t) (hT : t < T) (hU : t < a + U) :
    (Y t).h = (Z (t-a)).h := by
  have he := uniq (H.shift ha) J (by simpa using h) (t-a)
    ⟨sub_nonneg.mpr ht,sub_lt_sub_right hT _⟩ ⟨sub_nonneg.mpr ht,by linarith⟩
  rw [add_sub_cancel] at he
  exact congrArg supp he

theorem Slab.paste (H : Slab μ f ϕ T Y) (J : Slab μ f ϕ U Z)
    (uniq : Unique μ f ϕ) (ha : a ∈ Ico 0 T) (h : (Y a).K = (Z 0).K) :
    ∃ W, Slab μ f ϕ (a+U) W ∧ W 0 = Y 0 := by
  obtain ⟨g,hg,hg'⟩ := H.smooth
  obtain ⟨k,hk,hk'⟩ := J.smooth
  let W := fun t => if t ≤ a then Y t else Z (t-a)
  let F := fun t => if t ≤ a then g t else k (t-a)
  have hr {t : ℝ} (ht : a < t) (hU : t < a+U) : t-a ∈ Ico 0 U :=
    ⟨(sub_pos.mpr ht).le,by linarith⟩
  have hleft {t : ℝ} (ht : t ≤ a) :
      ∀ᶠ z in 𝓝 t, F z = g z ∧ (W z).h = (Y z).h := by
    filter_upwards [gt_mem_nhds (ht.trans_lt ha.2),
      gt_mem_nhds (ht.trans_lt (lt_add_of_pos_right _ J.positive))] with z hT hU
    rcases le_or_gt z a with hz|hz
    · simp [F,W,hz]
    have he := H.overlap J uniq ha h hz.le hT hU
    simp only [F,W,ite_eq_right hz.not_ge,hk _ (hr hz hU),hg _ ⟨ha.1.trans hz.le,hT⟩,he,and_self]
  refine ⟨W,⟨add_pos_of_nonneg_of_pos ha.1 J.positive,⟨F,?_,?_⟩,?_⟩,ite_eq_left ha.1⟩
  · intro t ht
    rcases le_or_gt t a with hz|hz
    · simpa only [W,F,ite_eq_left hz] using hg t ⟨ht.1,hz.trans_lt ha.2⟩
    simpa only [W,F,ite_eq_right hz.not_ge] using hk (t-a) (hr hz ht.2)
  · intro t ht x
    rcases le_or_gt t a with hz|hz
    · apply (hg' t ⟨ht.1,hz.trans_lt ha.2⟩ x).congr_of_eventuallyEq
      filter_upwards [(continuous_fst.tendsto (t,x.val)).eventually (hleft hz)] with p hp
      exact congrFun hp.1 p.2
    have hc := (hk' _ (hr hz ht.2) x).comp (f:=fun p : ℝ × Ambient n => (p.1-a,p.2))
      (t,x.val) ((contDiffAt_fst.sub contDiffAt_const).prodMk contDiffAt_snd)
    apply hc.congr_of_eventuallyEq
    filter_upwards [(continuous_fst.tendsto (t,x.val)).eventually
      (lt_mem_nhds hz)] with p hp
    exact congrFun (show F p.1 = k (p.1-a) from ite_eq_right (not_le.mpr hp)) p.2
  intro t ht x
  rcases le_or_gt t a with hz|hz
  · have hh : HasDerivWithinAt (fun z => (Y z).h x) (rate μ f ϕ (Y t) x) (Ico 0 (a+U)) t := by
      apply (H.equation t ⟨ht.1,hz.trans_lt ha.2⟩ x).mono_of_mem_nhdsWithin
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (gt_mem_nhds (hz.trans_lt ha.2))] with z hz hT using ⟨hz.1,hT⟩
    have he : W t = Y t := ite_eq_left hz
    rw [he]
    apply hh.congr_of_eventuallyEq _ (by rw [he])
    filter_upwards [(hleft hz).filter_mono nhdsWithin_le_nhds] with z he using
      DFunLike.congr_fun he.2 x
  have hd := (J.equation _ (hr hz ht.2) x).hasDerivAt
    (Ico_mem_nhds (sub_pos.mpr hz) (hr hz ht.2).2)
  have hh : HasDerivAt (fun z => (Z (z-a)).h x) (rate μ f ϕ (Z (t-a)) x) t := by
    simpa [Function.comp_def] using hd.comp t ((hasDerivAt_id' t).sub_const a)
  rw [show W t = Z (t-a) from ite_eq_right hz.not_ge]
  apply HasDerivAt.hasDerivWithinAt
  apply hh.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hz] with z hzt
  rw [show W z = Z (z-a) from ite_eq_right (not_le.mpr hzt)]

end Orlicz.Nonlocal
