import Orlicz.CounterEnergy
import ParabolicCurvature.Analysis.Response

/-! # An estimate for the last unit of time -/

noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff NNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical ChristoffelMinkowski.Short
open TauCeti TauCeti.ParabolicSpaceTime
open ParabolicCurvature.Analysis
open MvPolynomial

namespace Orlicz.Counter.Time

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 750000

attribute [local instance] derivativesGroup derivativesSpace bilinearGroup bilinearSpace
  dualGroup dualSpace derivativesFinite

open ParabolicCurvature ParabolicCurvature.Evolution

namespace Spectrum

theorem ball_bound {r : ℝ} (hr : 0 < r) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : S, c ≤ (area 2).real (ball x r) := by
  let U := fun x : S => ball x (r/2)
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover U (fun _ => isOpen_ball)
    (fun x _ => mem_iUnion.mpr ⟨x,mem_ball_self (half_pos hr)⟩)
  have hn : t.Nonempty := by
    let x : S := ⟨e 0, by simp [norm_e]⟩
    obtain ⟨y,hy,_⟩ := mem_iUnion₂.mp (ht (mem_univ x))
    exact ⟨y,hy⟩
  let f (y : S) := (area 2).real (U y)
  obtain ⟨y,hy,hm⟩ := t.exists_min_image f hn
  have hp : 0 < f y := ENNReal.toReal_pos (measure_ball_pos _ _ (half_pos hr)).ne'
    (measure_ne_top _ _)
  refine ⟨_,hp,fun z => ?_⟩
  obtain ⟨x,hx,hxz⟩ := mem_iUnion₂.mp (ht (mem_univ z))
  apply (hm x hx).trans
  refine measureReal_mono ?_
  intro w hw
  have h₁ : dist w x < r/2 := hw
  have h₂ : dist z x < r/2 := hxz
  rw [dist_comm z x] at h₂
  exact mem_ball.mpr (by linarith [dist_triangle w x z])

def energyOf (v : S → ℝ) := ∫ z, weight 0 0 z * (v z)^2 ∂area 2

theorem small_value {K c : ℝ} (hK : 0 < K) (hc : 0 < c) :
    ∃ d : ℝ, 0 < d ∧ ∀ (b : ℝ), 0 < b → ∀ v : S → ℝ,
      (∀ u z, dist (v u) (v z) ≤ K * b * dist u z) →
      energyOf v < d * b^2 → ∀ u, |v u| ≤ c*b := by
  let r := c/(2*K)
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨a,ha,hm⟩ := ball_bound hr
  refine ⟨a*c^2/8,by positivity,?_⟩
  intro b hb v hl he u
  by_contra! h
  have hv : Continuous v :=
    (LipschitzWith.of_dist_le_mul (K := (K*b).toNNReal)
      (by rw [Real.coe_toNNReal _ (by positivity)]; exact hl)).continuous
  have hi : Integrable (fun z => weight 0 0 z * v z ^ 2) (area 2) :=
    integrable_cont _ (refWeight.continuous.mul (hv.pow 2))
  have hs : ∀ z ∈ ball u r, (c*b)^2/8 ≤ weight 0 0 z * v z^2 := by
    intro z hz
    have hh := hl u z
    rw [Real.dist_eq] at hh
    have hd : |v u - v z| ≤ c*b/2 := calc
      _ ≤ K*b*dist u z := hh
      _ ≤ K*b*r := by gcongr; rw [dist_comm]; exact (mem_ball.mp hz).le
      _ = _ := by unfold r; field_simp
    have h₁ : c*b/2 ≤ |v z| := by linarith [abs_sub_abs_le_abs_sub (v u) (v z)]
    have h₂ := pow_le_pow_left₀ (by positivity) h₁ 2
    rw [sq_abs] at h₂
    linarith [mul_le_mul_of_nonneg_right (weight_bounds z).1 (sq_nonneg (v z))]
  have hh := (setIntegral_mono_on (integrableOn_const (μ:=area 2) (by finiteness))
    hi.integrableOn measurableSet_ball hs).trans (setIntegral_le_integral hi
      (Eventually.of_forall fun z => mul_nonneg (by linarith [(weight_bounds z).1]) (sq_nonneg _)))
  rw [setIntegral_const,smul_eq_mul] at hh
  unfold energyOf at he
  linarith [mul_le_mul_of_nonneg_right (hm u) (sq_nonneg (c*b))]

theorem interpolate {α : ℝ≥0} (hα : 0 < α) (hα₁ : α < 1)
    {K c : ℝ} (hK : 0 < K) (hc : 0 < c) :
    ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ (b : ℝ), 0 < b → ∀ {X : Type} [MetricSpace X] (v : X → ℝ),
      (∀ u z, dist (v u) (v z) ≤ K * b * dist u z) → (∀ u, |v u| ≤ e₀*b) →
      ∃ g : HolderSpace α X ℝ, (∀ u, g u = v u) ∧ ‖g‖ ≤ c*b := by
  have ha : 0 < (α:ℝ) := hα
  have hb : (0:ℝ) < 1 - α := sub_pos.mpr hα₁
  have ht : Tendsto (fun r : ℝ => K * r ^ (1-(α:ℝ))) (𝓝[>] 0) (𝓝 0) := by
    have hh : ContinuousAt (fun r : ℝ => r ^ (1-(α:ℝ))) 0 :=
      continuousAt_id.rpow_const (Or.inr hb.le)
    simpa [Real.zero_rpow hb.ne'] using (hh.continuousWithinAt (s:=Ioi 0)).tendsto.const_mul K
  obtain ⟨r,hr,h⟩ := (Eventually.and (eventually_mem_nhdsWithin) (ht.eventually (gt_mem_nhds (half_pos hc)))).exists
  have hr' : 0 < r := hr
  have h' : K*r^(1-(α:ℝ)) < c/2 := h
  let e₀ := min (c/2) (c/4 * r ^ (α:ℝ))
  have he : 0 < e₀ := by unfold e₀; positivity
  refine ⟨_,he,?_⟩
  intro b hb' X inst v hl hs
  have he' : ∀ u, ‖v u‖ ≤ c/2*b := fun u => (hs u).trans
    (mul_le_mul_of_nonneg_right (min_le_left _ _) hb'.le)
  suffices hh : ∀ u z, dist (v u) (v z) ≤ c/2*b*dist u z ^ (α:ℝ) by
    obtain ⟨g,hg,hg'⟩ := holder_of_bounds hα v (by positivity) (by positivity) he' hh
    exact ⟨g,hg,hg'.trans_eq (by ring)⟩
  intro u z
  rcases eq_or_ne u z with h|h
  · subst z; rw [dist_self]; positivity
  have hd := dist_pos.mpr h
  rcases le_total (dist u z) r with h₁|h₁
  · have hh : K * dist u z ^ (1-(α:ℝ)) ≤ c/2 :=
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hd.le h₁ hb.le) hK.le).trans h'.le
    apply (hl u z).trans
    have h₂ := mul_le_mul_of_nonneg_right hh (show 0 ≤ b * dist u z^(α:ℝ) by positivity)
    have h₃ : dist u z ^ (1-(α:ℝ)) * dist u z ^ (α:ℝ) = dist u z := by
      rw [← Real.rpow_add hd,sub_add_cancel,Real.rpow_one]
    linear_combination h₂ - K*b*h₃
  · have hh : e₀ ≤ c/4 * dist u z ^ (α:ℝ) :=
      (min_le_right _ _).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr'.le h₁ ha.le)
        (by positivity))
    rw [Real.dist_eq]
    linarith [abs_sub (v u) (v z),hs u,hs z,mul_le_mul_of_nonneg_right hh hb'.le]

end Spectrum
end Orlicz.Counter.Time
