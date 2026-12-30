import Orlicz.CounterCapsBase
import Mathlib.Analysis.Calculus.DSlope

/-! # Cutting off the two perturbations without changing them near zero -/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace Orlicz.Counter

set_option maxHeartbeats 600000
set_option synthInstance.maxSize 1024

private def cut (r : ℝ) := Real.smoothTransition (2-r)

private theorem cut_smooth : ContDiff ℝ ∞ cut :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

theorem flat_deriv {h : ℝ → ℝ} (hc : ContDiff ℝ ∞ h) (hz : ∀ s ≤ 0, h s = 0)
    {r : ℝ} (hr : r ≤ 0) : deriv h r = 0 := by
  apply (uniqueDiffWithinAt_Iic r).eq_deriv _
    ((hc.differentiable (by simp) r).hasDerivAt.hasDerivWithinAt)
  exact (hasDerivAt_const r (0 : ℝ)).hasDerivWithinAt.congr
    (fun s hs => hz s (hs.trans hr)) (hz r hr)

private theorem cut_bound {h : ℝ → ℝ} (hc : ContDiff ℝ ∞ h) (hz : ∀ s ≤ 0, h s = 0) :
    ∀ᶠ b in 𝓝[>] (0:ℝ), ∀ s : ℝ, |deriv (fun t => cut (t/b)*h t) s| < 1 / 4 := by
  let B : ℝ × ℝ → ℝ := fun q =>
    deriv cut q.2 * q.2 * dslope h 0 (q.1*q.2) + cut q.2 * deriv h (q.1*q.2)
  have hc' : Continuous (deriv cut) := (contDiff_infty_iff_deriv.mp cut_smooth).2.continuous
  have hd : Continuous (deriv h) := (contDiff_infty_iff_deriv.mp hc).2.continuous
  have he : Continuous (dslope h 0) := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    by_cases h₀ : x = 0
    · subst x
      exact continuousAt_dslope_same.mpr (hc.differentiable (by simp) _)
    · exact (continuousAt_dslope_of_ne h₀).mpr hc.continuous.continuousAt
  have hB : Continuous B := by
    unfold B
    have := cut_smooth.continuous
    fun_prop
  have hv : ({0} : Set ℝ) ×ˢ Icc (0:ℝ) 2 ⊆ {p | |B p| < 1/4} := by
    rintro ⟨a,r⟩ ⟨hx,_⟩
    change a = (0 : ℝ) at hx
    norm_num [B, hx, flat_deriv hc hz le_rfl]
  obtain ⟨U,V,hU,_,hu,hv,hw⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc
    (isOpen_lt hB.abs continuous_const) hv
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hU.mem_nhds (hu (mem_singleton _))),
    self_mem_nhdsWithin] with b hb hb' s
  change 0 < b at hb'
  by_cases hs : s ≤ 0
  · have hh : ContDiff ℝ ∞ (fun t => cut (t/b) * h t) :=
      (cut_smooth.comp (contDiff_id.div_const b)).mul hc
    rw [flat_deriv hh (fun t ht => by rw [hz t ht, mul_zero]) hs]
    norm_num
  by_cases ha : 2 < s / b
  · have h₀ : (fun t => cut (t/b)*h t) =ᶠ[𝓝 s] fun _ => 0 := by
      filter_upwards [(show Continuous (fun t : ℝ => t/b) by fun_prop).continuousAt
        (x := s) |>.eventually (lt_mem_nhds ha)] with t ht
      rw [cut, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ht.le),zero_mul]
    rw [h₀.deriv_eq]
    norm_num
  let r := s / b
  have hr : r ∈ Icc (0:ℝ) 2 := ⟨div_nonneg (not_le.mp hs).le hb'.le, not_lt.mp ha⟩
  have h₁ : |B (b,r)| < 1/4 := hw ⟨hb,hv hr⟩
  have h₂ : b * r = s := mul_div_cancel₀ _ hb'.ne'
  have h₃ : s * dslope h 0 s = h s := by
    simpa only [smul_eq_mul, sub_zero, hz 0 le_rfl] using sub_smul_dslope h 0 s
  have h₄ := ((cut_smooth.differentiable (by simp) r).hasDerivAt.comp s
    ((hasDerivAt_id' s).div_const b)).mul ((hc.differentiable (by simp) s).hasDerivAt)
  change |deriv ((cut ∘ fun t => t / b) * h) s| < _
  rw [h₄.deriv]
  apply Eq.trans_lt (congrArg abs ?_) h₁
  simp only [B, h₂, Function.comp_apply, show s/b = r from rfl]
  conv_lhs => rw [← h₃, ← h₂]
  field_simp
  rw [h₂]

theorem J_smooth {F : ℝ → Fin 2 → ℝ} (h : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (J F) :=
  ((contDiff_pi.mp h 0).comp ((contDiff_id.sub contDiff_const).sub contDiff_const)).add
    ((contDiff_pi.mp h 1).comp (contDiff_const.sub contDiff_id))

theorem J_deriv {F : ℝ → Fin 2 → ℝ} (h : ContDiff ℝ ∞ F) (s : ℝ) :
    deriv (J F) s = deriv (fun t => F t 0) (s-1-R) - deriv (fun t => F t 1) (1-R-s) := by
  have h₀ := (((contDiff_pi.mp h 0).differentiable (by simp) (s-1-R)).hasDerivAt.comp s
    (((hasDerivAt_id' s).sub_const 1).sub_const R))
  have h₁ := (((contDiff_pi.mp h 1).differentiable (by simp) (1-R-s)).hasDerivAt.comp s
    ((hasDerivAt_id' s).const_sub (1-R)))
  simpa only [J, Function.comp_def, mul_one, mul_neg_one, sub_eq_add_neg] using! (h₀.add h₁).deriv

theorem cutoff {F : ℝ → Fin 2 → ℝ} (h : ContDiff ℝ ∞ F) (hz : ∀ s ≤ 0, F s = 0) :
    ∃ G : ℝ → Fin 2 → ℝ, ContDiff ℝ ∞ G ∧ (∀ s ≤ 0, G s = 0) ∧
      (∀ᶠ s in 𝓝 0, G s = F s) ∧ ∀ s, |deriv (J G) s| < 1 / 2 := by
  have hb (i : Fin 2) := cut_bound (contDiff_pi.mp h i) (fun s hs => congrFun (hz s hs) i)
  obtain ⟨b,hb',h₀,h₁⟩ := ((eventually_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)).and
    ((hb 0).and (hb 1))).exists
  change 0 < b at hb'
  let G := fun s i => cut (s/b) * F s i
  have hg : ContDiff ℝ ∞ G := contDiff_pi.mpr fun i =>
    (cut_smooth.comp (contDiff_id.div_const b)).mul (contDiff_pi.mp h i)
  refine ⟨G,hg,fun s hs => by ext; simp [G,hz s hs],?_,fun s => ?_⟩
  · filter_upwards [gt_mem_nhds hb'] with s hs
    have hy : 1 ≤ 2-s/b := by linarith [(div_lt_one hb').mpr hs]
    ext i
    simp only [G,cut,Real.smoothTransition.one_of_one_le hy,one_mul]
  · rw [J_deriv hg]
    exact (abs_sub _ _).trans_lt (by linarith [h₀ (s-1-R),h₁ (1-R-s)])

end Orlicz.Counter
