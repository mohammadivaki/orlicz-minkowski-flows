import Orlicz.ApproxLaw
import Orlicz.Selection
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-! # The reciprocal at the origin and equality of finite Borel measures

In Theorem 2.7 the speed is given only for positive arguments. As its
limit at the origin is infinite, the reciprocal has the continuous
extension with value zero. No choice of a value for the original speed
at zero affects this extension or its integral.
-/

noncomputable section

open Set Filter Topology MeasureTheory ConvexBody
open scoped RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace Orlicz

open Approx

variable {n : ℕ} {ϕ : ℝ → ℝ} {μ : Measure (Directions n)} {K : Body n} {γ : ℝ}

/-- The reciprocal on the positive half-line, extended by zero. -/
def reciprocal (ϕ : ℝ → ℝ) (s : ℝ) := if 0 < s then 1 / ϕ s else 0

@[simp] theorem reciprocal_zero (ϕ : ℝ → ℝ) : reciprocal ϕ 0 = 0 := by
  simp [reciprocal]

theorem reciprocal_of_pos (ϕ : ℝ → ℝ) {s : ℝ} (hs : 0 < s) :
    reciprocal ϕ s = 1 / ϕ s := ite_eq_left hs

theorem reciprocal_nonneg (A : Law ϕ) (s : ℝ) : 0 ≤ reciprocal ϕ s := by
  unfold reciprocal
  split
  · exact one_div_nonneg.mpr (A.pos _ ‹_›).le
  exact le_rfl

theorem reciprocal_continuous (hp : ∀ s, 0 < s → 0 < ϕ s) (hc : ContinuousOn ϕ (Ioi 0))
    (blow : Tendsto ϕ (𝓝[>] 0) atTop) : Continuous (reciprocal ϕ) := by
  have hr : ContinuousOn (reciprocal ϕ) (Ici 0) := by
    intro x hx
    rcases (show 0 ≤ x from hx).eq_or_lt with rfl | h
    · apply continuousWithinAt_Ioi_iff_Ici.mp
      change Tendsto _ _ (𝓝 (reciprocal ϕ 0))
      rw [reciprocal_zero]
      refine (tendsto_inv_atTop_zero.comp blow).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      simp only [Function.comp_apply,reciprocal_of_pos ϕ (show 0 < s from hs),one_div]
    have h' : ContinuousAt (fun s => 1 / ϕ s) x :=
      continuousAt_const.div (hc.continuousAt (Ioi_mem_nhds h)) (hp x h).ne'
    exact (h'.congr (eventually_of_mem (Ioi_mem_nhds h) fun _ hs =>
      (reciprocal_of_pos ϕ hs).symm)).continuousWithinAt
  have he : (fun s : ℝ => reciprocal ϕ (max s 0)) = reciprocal ϕ := by
    funext s
    rcases le_total s 0 with h|h
    · rw [max_eq_right h,reciprocal_zero,reciprocal,ite_eq_right (not_lt.mpr h)]
    rw [max_eq_left h]
  exact he ▸ (show Continuous (fun s : ℝ => reciprocal ϕ (max s 0)) from
    hr.comp_continuous (continuous_id.max continuous_const) (fun s => mem_Ici.mpr (le_max_right s 0)))

/-- An auxiliary representative for use with the weak formulation. -/
def zeroExtension (ϕ : ℝ → ℝ) (s : ℝ) := if 0 < s then ϕ s else 0

theorem reciprocal_eq (ϕ : ℝ → ℝ) (s : ℝ) : reciprocal ϕ s = 1 / zeroExtension ϕ s := by
  by_cases hs : 0 < s <;> simp [reciprocal,zeroExtension,hs]

theorem primitive_zeroExtension (ϕ : ℝ → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    primitive (zeroExtension ϕ) s = primitive ϕ s := by
  apply intervalIntegral.integral_congr_ae
  rw [uIoc_of_le hs]
  exact ae_of_all _ fun t ht => by rw [zeroExtension,ite_eq_left ht.1]

theorem zeroExtension_assumption (A : Law ϕ) (blow : Tendsto ϕ (𝓝[>] 0) atTop) :
    Assumption (zeroExtension ϕ) := by
  have he (s) (hs : s ∈ Ioi (0 : ℝ)) : zeroExtension ϕ s = ϕ s := ite_eq_left hs
  refine ⟨by simp [zeroExtension],fun s hs => (A.pos s hs).trans_eq (he s hs).symm,
    A.cont.congr he,blow.congr' ?_,A.growth.congr' ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with s hs using (he s hs).symm
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs using
    (primitive_zeroExtension ϕ hs).symm

/-- An open set of positivity has positive mass precisely when it meets the support. -/
theorem cap_pos_iff (μ : Measure (Directions n)) (p : Profile n) :
    0 < μ {u | 0 < p u} ↔ ¬ μ.support ⊆ {u | p u ≤ 0} := by
  constructor
  · intro hm h
    obtain ⟨x,hx,hx'⟩ := Measure.nonempty_inter_support_of_pos hm
    exact (not_lt.mpr (show p x ≤ 0 from h hx')) (show 0 < p x from hx)
  intro h
  obtain ⟨x,hx,hx'⟩ := not_subset.mp h
  change ¬ p x ≤ 0 at hx'
  exact (Measure.mem_support_iff_forall _).mp hx _
    ((isOpen_lt continuous_const p.continuous).mem_nhds (show 0 < p x from lt_of_not_ge hx'))

theorem spanning_iff_support (μ : Measure (Directions n)) :
    Spanning μ ↔ ∀ v : Directions n, ¬ μ.support ⊆ {u | ⟪v.val,u.val⟫ ≤ 0} := by
  apply forall_congr'
  intro v
  simpa only [hat, ContinuousMap.coe_mk, max_le_iff, le_refl, true_and] using cap_pos_iff μ (hat v)

section Finite

variable [IsFiniteMeasure μ]

/-- The area measure agrees with the measure whose density is the
extended reciprocal multiplied by γ. -/
theorem WeakSolution.extended_measure_eq (h : WeakSolution μ (zeroExtension ϕ) K γ)
    (A : Law ϕ) (blow : Tendsto ϕ (𝓝[>] 0) atTop) (hγ : 0 < γ) :
    areaMeasure n K = μ.withDensity (fun u => ENNReal.ofReal (γ * reciprocal ϕ (supp K u))) := by
  have hc : Continuous (fun u => γ * reciprocal ϕ (supp K u)) :=
    continuous_const.mul ((reciprocal_continuous A.pos A.cont blow).comp (supp K).continuous)
  let _ := isFiniteMeasure_withDensity_ofReal (Approx.integrable_cont μ hc).hasFiniteIntegral
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro ψ
  rw [integral_withDensity_eq_integral_toReal_smul hc.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine (h ψ.toContinuousMap).trans ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (mul_nonneg hγ.le (reciprocal_nonneg A _)),
    smul_eq_mul,reciprocal_eq]
  change γ * (ψ u * _) = γ * _ * ψ u
  ring

theorem WeakSolution.measure_eq (h : WeakSolution μ ϕ K γ)
    (A : Assumption ϕ) (hK : Admissible K) (hγ : 0 < γ) :
    areaMeasure n K = μ.withDensity (fun u => ENNReal.ofReal (γ * reciprocal ϕ (supp K u))) := by
  have he (u) : zeroExtension ϕ (supp K u) = ϕ (supp K u) := by
    have hu : 0 ≤ supp K u := by simpa [supp] using inner_le_innerSupportFun u.val hK.1
    rcases hu.eq_or_lt with h₀|h₀
    · simp [← h₀,zeroExtension,A.zero]
    exact ite_eq_left h₀
  have hw : WeakSolution μ (zeroExtension ϕ) K γ := by
    intro ψ
    simpa only [he] using h ψ
  exact hw.extended_measure_eq A.law A.blow hγ

end Finite

end Orlicz
