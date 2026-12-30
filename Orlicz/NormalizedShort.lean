import Orlicz.NormalizedShortMultiplier
import Mathlib.Topology.MetricSpace.Contracting

/-! # The short-time problem for (2.1)

For each continuous function of time η solve the local equation with
coefficient η. The bounds for the support ratio and for the multiplier
yield a contraction in the uniform norm on a short interval. At its
fixed point the local solution satisfies (2.1). All estimates are uniform
over the family of initial data in the local existence theorem.
-/

noncomputable section

open Set Filter Topology MeasureTheory ConvexBody
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace Orlicz.Nonlocal

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000

variable {n : ℕ} {a b t T U : ℝ} {μ : Measure (Directions n)} {f : Profile n}
    {ϕ : ℝ → ℝ} {Y Z : ℝ → Surface n} {u : Directions n} {M N : Surface n}
    {η ξ : C(Icc (0:ℝ) T,ℝ)}

open Metric
open scoped NNReal
variable [IsFiniteMeasure μ]

/-- The nonlocal coefficient is a fixed point in the space of continuous
functions on the time interval. -/
theorem coefficient_fixed_point {B : ℝ} (hB : 0 < B)
    (d : Datum f μ) (P : Speed ϕ)
    (solve : ∀ η : C(Icc (0:ℝ) T,ℝ), ‖η‖ ≤ B →
      ∃ Y, Forced f ϕ T η Y ∧ Bounded a b T Y ∧ Y 0 = M)
    (bound : ∀ {Y : ℝ → Surface n}, Bounded a b T Y →
      ∀ t ∈ Icc 0 T, |zeta μ ϕ (Y t)| ≤ B)
    (lip : ∀ {η ξ : C(Icc (0:ℝ) T,ℝ)} {Y Z : ℝ → Surface n}, ‖η‖ ≤ B → ‖ξ‖ ≤ B →
      Forced f ϕ T η Y → Forced f ϕ T ξ Z → Bounded a b T Y → Bounded a b T Z → Y 0 = Z 0 →
      ∀ t ∈ Icc 0 T, dist (zeta μ ϕ (Y t)) (zeta μ ϕ (Z t)) ≤ 1/2 * dist η ξ) :
    ∃ Y, Slab μ f ϕ T Y ∧ Y 0 = M := by
  let A := closedBall (0 : C(Icc (0:ℝ) T,ℝ)) B
  have hc : IsComplete A := isClosed_closedBall.isComplete
  have := hc.completeSpace_coe
  have ha (η : A) : ‖η.val‖ ≤ B := mem_closedBall_zero_iff.mp η.prop
  choose Y hY hb h₀ using fun η : A => solve η.val (ha η)
  let F : A → C(Icc (0:ℝ) T,ℝ) := fun η =>
    ⟨fun t => zeta μ ϕ (Y η t.val),
      continuousOn_iff_continuous_domRestrict.mp
        (zeta_regular (hY η).positive d P (hY η).spatial).continuousOn⟩
  have hF (η : A) : F η ∈ A :=
    mem_closedBall_zero_iff.mpr ((ContinuousMap.norm_le _ hB.le).mpr
      (fun t => bound (hb η) t.val t.prop))
  let G := fun η : A => (⟨F η,hF η⟩ : A)
  have hg : ContractingWith (1/2) G := by
    refine ⟨by norm_num,lipschitzWith_iff_dist_le_mul.mpr (fun η ξ => ?_)⟩
    change dist (F η) (F ξ) ≤ ((1/2 : ℝ≥0):ℝ) * dist η.val ξ.val
    rw [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
    exact (ContinuousMap.dist_le (by positivity)).mpr fun t =>
      lip (ha η) (ha ξ) (hY η) (hY ξ) (hb η) (hb ξ) ((h₀ η).trans (h₀ ξ).symm) _ t.prop
  let z : A := ⟨0,mem_closedBall_self hB.le⟩
  obtain ⟨η,he,_⟩ := hg.exists_fixedPoint z (edist_ne_top _ _)
  have he' : F η = η.val := congrArg Subtype.val he
  exact ⟨Y η,(hY η).slab d P (fun t => DFunLike.congr_fun he'.symm t),h₀ η⟩

private theorem short_interval (R : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), R*t ≤ ε := by
  have hc : Tendsto (fun t => R*t) (𝓝[>] (0:ℝ)) (𝓝 (R*0)) :=
    (continuous_const.mul continuous_id).continuousWithinAt
  exact (hc.eventually (gt_mem_nhds (by simpa using he : R*0 < ε))).mono
    fun _ h => le_of_lt h

/-- Only the prescribed-coefficient local equation enters the
short-time existence hypothesis. -/
theorem short_time (d : Datum f μ) (P : Speed ϕ) (A : LocalSolvability f ϕ) :
    ShortTime μ f ϕ := by
  intro L S hS
  obtain ⟨a,b,ha,hab,hsolve⟩ := A L S hS
  have hb := ha.trans_le hab
  obtain ⟨B,C,hB,hC,hbnd,hz⟩ := multiplier_bounds d P ha hab
  obtain ⟨U,hU,hU'⟩ := hsolve B hB
  obtain ⟨R,_,hr⟩ := response_ratio d P ha hab
  let D := 2*(b/a)
  have hD : 0 < D := by unfold D; positivity
  obtain ⟨T,ht,h₁,h₂,h₃⟩ := ((eventually_mem_set.mpr (Ioc_mem_nhdsGT hU)).and
    ((short_interval R (half_pos one_pos)).and
      ((short_interval (D*(B+B)) one_pos).and (short_interval (C*D) (half_pos one_pos))))).exists
  refine ⟨T,ht.1,hU'.mono fun i hi => ?_⟩
  refine coefficient_fixed_point hB d P (hi T ht) ?_ ?_
  · intro Y hY t ht'
    exact hbnd (Y t) (fun u => (hY t ht' u).1)
  intro η ξ Y Z hη hξ H J hY hZ h₀ t ht'
  have hdist : dist η ξ ≤ B+B := by
    simpa only [dist_zero_right,dist_zero_left] using
      (dist_triangle η 0 ξ).trans (add_le_add (by simpa using hη : dist η 0 ≤ B)
        (by simpa using hξ : dist 0 ξ ≤ B))
  have hd : D * dist η ξ * T ∈ Icc (0:ℝ) 1 :=
    ⟨mul_nonneg (mul_nonneg hD.le dist_nonneg) ht.1.le,
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdist hD.le) ht.1.le).trans h₂⟩
  have hm := hr h₁ H J hY hZ h₀ t ht'
  have hn := hr h₁ J H hZ hY h₀.symm t ht'
  rw [dist_comm ξ η] at hn
  refine (hz (fun u => (hY t ht' u).1) (fun u => (hZ t ht' u).1) _ hd hm hn).trans ?_
  rw [show C*(D*dist η ξ*T) = C*D*T*dist η ξ by ring]
  exact mul_le_mul_of_nonneg_right h₃ dist_nonneg

end Orlicz.Nonlocal
