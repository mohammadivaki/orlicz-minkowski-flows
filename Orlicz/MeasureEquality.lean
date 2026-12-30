import Orlicz.MeasureEqualityBase
import Orlicz.EvenMeasures

/-! # Theorems 2.6 and 2.7 as equalities of Borel measures

Continuous test functions determine the measures. The support hypotheses
involve the great subspheres and the closed hemispheres themselves.
-/

noncomputable section

open Set Filter Topology MeasureTheory ConvexBody
open scoped RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace Orlicz
open Approx

variable {n : ℕ} {ϕ : ℝ → ℝ} {μ : Measure (Directions n)} {K : Body n} {γ : ℝ}
    {G : Symmetry n}

theorem fullSpan_iff_support (μ : Measure (Directions n)) :
    FullSpan μ ↔ ∀ v : Directions n, ¬ μ.support ⊆ {u | ⟪v.val,u.val⟫ = 0} := by
  apply forall_congr'
  intro v
  simpa only [segment, ContinuousMap.coe_mk, abs_nonpos_iff] using cap_pos_iff μ (segment v)

section Equations

variable [IsFiniteMeasure μ]

theorem Weighted.measure_eq (h : Weighted μ ϕ K γ) (A : Law ϕ)
    (hp : ∀ u, 0 < supp K u) (hγ : 0 < γ) :
    (areaMeasure n K).withDensity (fun u => ENNReal.ofReal (ϕ (supp K u))) =
      ENNReal.ofReal γ • μ := by
  have hc : Continuous (fun u => ϕ (supp K u)) :=
    A.cont.comp_continuous (supp K).continuous hp
  let _ := isFiniteMeasure_withDensity_ofReal (Approx.integrable_cont (areaMeasure n K) hc).hasFiniteIntegral
  let _ : IsFiniteMeasure (ENNReal.ofReal γ • μ) := ⟨by
    change ENNReal.ofReal γ * μ univ < ⊤
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro ψ
  rw [integral_withDensity_eq_integral_toReal_smul hc.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    integral_smul_measure, ENNReal.toReal_ofReal hγ.le, smul_eq_mul]
  refine Eq.trans ?_ (h ψ.toContinuousMap)
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (A.pos _ (hp u)).le,smul_eq_mul,mul_comm]
  rfl

/-- Theorem 2.6. For an even measure whose support lies on no great
subsphere, the weighted area measure is a positive multiple of μ. -/
theorem theorem_2_6_measure (hn : 0 < n) (A : Law ϕ)
    (hμ : ∀ v : Directions n, ¬ μ.support ⊆ {u | ⟪v.val,u.val⟫ = 0}) (hm : EvenMeasure μ) :
    ∃ (K : Body n) (γ : ℝ), Admissible K ∧ OriginSymmetric K ∧
      (∀ u, 0 < supp K u) ∧ 0 < γ ∧
      (areaMeasure n K).withDensity (fun u => ENNReal.ofReal (ϕ (supp K u))) =
        ENNReal.ofReal γ • μ := by
  obtain ⟨K,γ,hK,hs,hp,hγ,h⟩ := theorem_2_6 hn A ((fullSpan_iff_support μ).mpr hμ) hm
  exact ⟨K,γ,hK,hs,hp,hγ,h.measure_eq A hp hγ⟩

/-- Theorem 2.7. The density of the area measure with respect to μ
vanishes on the zero set of the support function. -/
theorem theorem_2_7_measure (hn : 0 < n) (A : Law ϕ) (blow : Tendsto ϕ (𝓝[>] 0) atTop)
    (hμ : ∀ v : Directions n, ¬ μ.support ⊆ {u | ⟪v.val,u.val⟫ ≤ 0})
    (hG : Orthogonal G) (hm : MeasureInvariant G μ) :
    ∃ (K : Body n) (γ : ℝ), Admissible K ∧ Invariant G (supp K) ∧
      0 < γ ∧ areaMeasure n K =
        μ.withDensity (fun u => ENNReal.ofReal (γ * reciprocal ϕ (supp K u))) := by
  obtain ⟨K,γ,hK,hs,hγ,h⟩ := theorem_2_7 hn (zeroExtension_assumption A blow)
    ((spanning_iff_support μ).mpr hμ) hG hm
  exact ⟨K,γ,hK,hs,hγ,h.extended_measure_eq A blow hγ⟩

end Equations

section Symmetry

/-- The intersection of the supporting half-spaces is K. -/
theorem mem_of_inner_le_supp {x : Ambient n} (h : ∀ u : Directions n, ⟪x,u.val⟫ ≤ supp K u) :
    x ∈ K := by
  have he : ConvexBody.singleton x ≤ K := by
    apply le_iff_forall_innerSupportFun_sphere_le.mpr
    intro u
    rw [innerSupportFun_singleton]
    exact h u
  exact he (show x ∈ ConvexBody.singleton x from rfl)

/-- Invariance of a support function under a linear isometry yields
invariance of the body under the same isometry. -/
theorem body_image (R : Ambient n ≃ₗᵢ[ℝ] Ambient n)
    (h : ∀ u, supp K (Newton.sphereIso R u) = supp K u) :
    R '' (K : Set (Ambient n)) = K := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    refine mem_of_inner_le_supp fun u => ?_
    obtain ⟨v,rfl⟩ := (Newton.sphereIso R).surjective u
    change ⟪R y,R v.val⟫ ≤ supp K (Newton.sphereIso R v)
    rw [R.inner_map_map,h v]
    exact inner_le_innerSupportFun _ hy
  intro hx
  refine ⟨R.symm x,mem_of_inner_le_supp fun u => ?_,R.apply_symm_apply _⟩
  rw [← R.inner_map_map,R.apply_symm_apply,← h u]
  exact inner_le_innerSupportFun _ hx

/-- Definition 2.5 in terms of images of Borel sets. -/
theorem invariant_preimage (R : Ambient n ≃ₗᵢ[ℝ] Ambient n)
    (h : ∀ U, MeasurableSet U → μ (Newton.sphereIso R '' U) = μ U)
    (U : Set (Directions n)) (hU : MeasurableSet U) :
    μ (Newton.sphereIso R ⁻¹' U) = μ U := by
  have he := h _ (hU.preimage (Newton.sphereIso R).continuous.measurable)
  rw [image_preimage_eq U (Newton.sphereIso R).surjective] at he
  exact he.symm

variable [IsFiniteMeasure μ]

/-- Theorem 2.6 with antipodal symmetry of the measure and the body
both expressed as equalities on sets. -/
theorem theorem_2_6_even (hn : 0 < n) (A : Law ϕ)
    (hμ : ∀ v : Directions n, ¬ μ.support ⊆ {u | ⟪v.val,u.val⟫ = 0})
    (hm : ∀ U, MeasurableSet U → μ (opposite '' U) = μ U) :
    ∃ (K : Body n) (γ : ℝ), Admissible K ∧
      (fun x : Ambient n => -x) '' (K : Set (Ambient n)) = K ∧
      (∀ u, 0 < supp K u) ∧ 0 < γ ∧
      (areaMeasure n K).withDensity (fun u => ENNReal.ofReal (ϕ (supp K u))) =
        ENNReal.ofReal γ • μ := by
  let R : Ambient n ≃ₗᵢ[ℝ] Ambient n := LinearIsometryEquiv.neg ℝ
  have he : EvenMeasure μ := by
    intro g hg
    rw [mem_singleton_iff.mp hg]
    exact invariant_preimage R hm
  obtain ⟨K,γ,hK,hs,hp,hγ,h⟩ := theorem_2_6_measure hn A hμ he
  exact ⟨K,γ,hK,body_image (K := K) R hs,hp,hγ,h⟩

/-- A single solution can be chosen invariant under every orthogonal
transformation preserving the measure. -/
theorem theorem_2_7_symmetric (hn : 0 < n) (A : Law ϕ) (blow : Tendsto ϕ (𝓝[>] 0) atTop)
    (hμ : ∀ v : Directions n, ¬ μ.support ⊆ {u | ⟪v.val,u.val⟫ ≤ 0}) :
    ∃ (K : Body n) (γ : ℝ), Admissible K ∧ 0 < γ ∧
      areaMeasure n K = μ.withDensity (fun u => ENNReal.ofReal (γ * reciprocal ϕ (supp K u))) ∧
      ∀ R : Ambient n ≃ₗᵢ[ℝ] Ambient n,
        (∀ U, MeasurableSet U → μ (Newton.sphereIso R '' U) = μ U) →
          R '' (K : Set (Ambient n)) = K := by
  let G := {R : Ambient n ≃ₗᵢ[ℝ] Ambient n |
    ∀ U, MeasurableSet U → μ (Newton.sphereIso R '' U) = μ U}
  let H : Symmetry n := (fun R => (Newton.sphereIso R : Directions n → Directions n)) '' G
  have hH : Orthogonal H := by
    rintro g ⟨R,_,rfl⟩
    exact ⟨R,rfl⟩
  have hi : MeasureInvariant H μ := by
    rintro g ⟨R,hR,rfl⟩
    exact invariant_preimage R hR
  obtain ⟨K,γ,hK,hs,hγ,h⟩ := theorem_2_7_measure hn A blow hμ hH hi
  exact ⟨K,γ,hK,hγ,h,fun R hR => body_image R (hs _ ⟨R,hR,rfl⟩)⟩

/-- Theorem 2.7 without a symmetry assumption. -/
theorem theorem_2_7_general (hn : 0 < n) (A : Law ϕ) (blow : Tendsto ϕ (𝓝[>] 0) atTop)
    (hμ : ∀ v : Directions n, ¬ μ.support ⊆ {u | ⟪v.val,u.val⟫ ≤ 0}) :
    ∃ (K : Body n) (γ : ℝ), Admissible K ∧ 0 < γ ∧
      areaMeasure n K = μ.withDensity (fun u => ENNReal.ofReal (γ * reciprocal ϕ (supp K u))) := by
  obtain ⟨K,γ,hK,hγ,h,_⟩ := theorem_2_7_symmetric hn A blow hμ
  exact ⟨K,γ,hK,hγ,h⟩

/-- Theorem 2.7 for an orthogonal subgroup. The argument does not require
the subgroup to be closed. -/
theorem theorem_2_7_group (hn : 0 < n) (A : Law ϕ) (blow : Tendsto ϕ (𝓝[>] 0) atTop)
    (hμ : ∀ v : Directions n, ¬ μ.support ⊆ {u | ⟪v.val,u.val⟫ ≤ 0})
    (G : Subgroup (Ambient n ≃ₗᵢ[ℝ] Ambient n))
    (hm : ∀ R ∈ G, ∀ U, MeasurableSet U → μ (Newton.sphereIso R '' U) = μ U) :
    ∃ (K : Body n) (γ : ℝ), Admissible K ∧
      (∀ R ∈ G, R '' (K : Set (Ambient n)) = K) ∧ 0 < γ ∧
      areaMeasure n K = μ.withDensity (fun u => ENNReal.ofReal (γ * reciprocal ϕ (supp K u))) := by
  obtain ⟨K,γ,hK,hγ,h,hs⟩ := theorem_2_7_symmetric hn A blow hμ
  exact ⟨K,γ,hK,fun R hR => hs R (hm R hR),hγ,h⟩

end Symmetry

end Orlicz
