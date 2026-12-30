import Orlicz.CounterVolBase

/-! # Differentiation of Volterra integrals with a continuous density -/

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Orlicz.Counter

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 650000

namespace Vol

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {b x : ℝ} {f g : ℝ → ℝ → E}

open intervalIntegral

theorem fixed {D : Set ℝ} (hd : D ∈ 𝓝 x) (hb : 0 ≤ b)
    (hf : ContinuousOn f.uncurry (D ×ˢ Icc 0 b))
    (hg : ContinuousOn g.uncurry (D ×ˢ Icc 0 b))
    (h : ∀ t ∈ D, ∀ s ∈ Icc 0 b, HasDerivAt (fun r => f r s) (g t s) t) :
    HasDerivAt (fun t => ∫ s in (0:ℝ)..b, f t s) (∫ s in (0:ℝ)..b, g x s) x := by
  let L : E →L[ℝ] (ℝ →L[ℝ] E) := StrongDual.smulRightL ℝ ℝ E 1
  have he (t) (ht : t ∈ D) (s) (hs : s ∈ Icc 0 b) :
      fderiv ℝ (fun r => f r s) t = L (g t s) := (h t ht s hs).hasFDerivAt.fderiv
  have hh : ContinuousOn (fun p : ℝ × ℝ => fderiv ℝ (fun r => f r p.2) p.1) (D ×ˢ Icc 0 b) := by
    exact (L.continuous.comp_continuousOn hg).congr (fun p hp => he _ hp.1 _ hp.2)
  have hh' := intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv
    (μ:=volume) (𝕜:=ℝ) (a:=0) (b:=b) (f:=f) hd (by rwa [uIcc_of_le hb])
    (fun s hs t ht => (h _ ht _ (by rwa [uIcc_of_le hb] at hs)).differentiableAt.differentiableWithinAt)
    (by rwa [uIcc_of_le hb])
  have hx := mem_of_mem_nhds hd
  have hi : IntervalIntegrable (g x) volume 0 b :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hb]; exact hg.uncurry_left x hx)
  rw [hasDerivAt_iff_hasFDerivAt]
  change HasFDerivAt _ (L _) _
  rw [← L.intervalIntegral_comp_comm hi]
  apply hh'.congr_fderiv
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hb]
  exact fun s hs => he _ hx s hs

theorem upper (hx : x ∈ Ioo 0 b)
    (hf : ContinuousOn f.uncurry (Ioo 0 b ×ˢ Icc 0 b)) :
    HasDerivAt (fun t => ∫ s in x..t, f t s) (f x x) x := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hI := isOpen_Ioo.mem_nhds hx
  have hc : ContinuousAt f.uncurry (x,x) :=
    hf.continuousAt (prod_mem_nhds hI (Icc_mem_nhds hx.1 hx.2))
  obtain ⟨d,hd,hδ⟩ := Metric.continuousAt_iff.mp hc ε hε
  filter_upwards [hI,Metric.ball_mem_nhds x hd] with t ht ht'
  have hi : IntervalIntegrable (f t) volume x t :=
    ((hf.uncurry_left t ht).mono (uIcc_subset_Icc ⟨hx.1.le,hx.2.le⟩ ⟨ht.1.le,ht.2.le⟩)).intervalIntegrable
  simp only [integral_same,sub_zero,Real.norm_eq_abs]
  rw [← intervalIntegral.integral_const,← intervalIntegral.integral_sub hi intervalIntegrable_const]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro s hs
  have hst := Real.dist_le_of_mem_uIcc (uIoc_subset_uIcc hs) (left_mem_uIcc (a:=x) (b:=t))
  rw [dist_comm x t] at hst
  exact le_of_lt (by
    rw [← dist_eq_norm]
    exact hδ (x:=(t,s)) (show max (dist t x) (dist s x) < d from
      max_lt ht' (lt_of_le_of_lt hst ht')))

theorem moving (hx : x ∈ Ioo 0 b)
    (hf : ContinuousOn f.uncurry (Ioo 0 b ×ˢ Icc 0 b))
    (hg : ContinuousOn g.uncurry (Ioo 0 b ×ˢ Icc 0 b))
    (h : ∀ t ∈ Ioo 0 b, ∀ s ∈ Icc 0 b, HasDerivAt (fun r => f r s) (g t s) t) :
    HasDerivAt (fun t => ∫ s in (0:ℝ)..t, f t s)
      ((∫ s in (0:ℝ)..x, g x s) + f x x) x := by
  have hs : Icc 0 x ⊆ Icc 0 b := Icc_subset_Icc_right hx.2.le
  have hsub : (Ioo 0 b ×ˢ Icc 0 x) ⊆ (Ioo 0 b ×ˢ Icc 0 b) := Set.prod_mono Subset.rfl hs
  have hd := fixed (isOpen_Ioo.mem_nhds hx) hx.1.le (hf.mono hsub) (hg.mono hsub)
    (fun t ht s hh => h t ht s (hs hh))
  apply (hd.add (upper hx hf)).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
  have ht' := hf.uncurry_left t ht
  have hi : IntervalIntegrable (f t) volume 0 x :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hx.1.le]; exact ht'.mono hs)
  have hj : IntervalIntegrable (f t) volume x t :=
    (ht'.mono (uIcc_subset_Icc ⟨hx.1.le,hx.2.le⟩ ⟨ht.1.le,ht.2.le⟩)).intervalIntegrable
  exact (integral_add_adjacent_intervals hi hj).symm

end Vol

end Orlicz.Counter
