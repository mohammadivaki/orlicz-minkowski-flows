import Orlicz.Flows
import Orlicz.MeasureEquality

/-! # The power laws in the abstract

For ϕ(s) = s^(1−p) the primitive from zero is s^p/p when p > 0.
The regular even problem also admits the logarithmic case and the
negative powers in Remark 2.2. For p > 1 the density in Theorem 2.7
vanishes when the support function vanishes.
-/

noncomputable section

open Set Filter Topology MeasureTheory ConvexBody
open scoped RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace Orlicz

variable {n : ℕ} {p γ : ℝ} {μ : Measure (Directions n)} {f : Profile n}
    {Z : C(Directions n,Ambient n)} {α : Directions n → Directions n}

/-- The stationary equation implies the equality of weighted area measures
for every real p, since the support of a regular solution is positive. -/
theorem Stationary.power_measure {L : Surface n} (h : Stationary f (powerSpeed p) L γ)
    (hf : ∀ u, 0 < f u) (hγ : 0 < γ) :
    (areaMeasure n L.K).withDensity (fun u => ENNReal.ofReal (L.h u ^ (1-p))) =
      ENNReal.ofReal γ • dataMeasure f := by
  have hc : Continuous (fun u => L.h u ^ (1-p)) :=
    (speed_power p).smooth.continuousOn.comp_continuous L.h.continuous L.pos
  rw [L.area,dataMeasure,← withDensity_mul _ L.σ.continuous.measurable.ennreal_ofReal
    hc.measurable.ennreal_ofReal,← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  apply withDensity_congr_ae
  refine ae_of_all _ fun u => ?_
  simp only [Pi.mul_apply,Pi.smul_apply,smul_eq_mul,← ENNReal.ofReal_mul (L.sigma_pos u).le,
    ← ENNReal.ofReal_mul hγ.le]
  congr 1
  have hu : f u * L.h u ^ (1-p) * L.σ u = γ := h u
  rw [← hu]
  have h₀ := (hf u).ne'
  field_simp

/-- The regular even Lᵖ-Minkowski problem for −n−1 < p. The normalized
flow starts at the given embedding and subconverges smoothly. -/
theorem theorem_2_1_power_geometric (hn : 0 < n) (hp : -(n:ℝ)-1 < p)
    (hf : Paper.Smooth f) (hpos : ∀ u, 0 < f u) (M : Surface n) (I : InitialEmbedding M Z α)
    (he : ∀ u, f (opposite u) = f u) (hs : OriginSymmetric M.K) :
    ∃ X : Path n, X.M 0 = M ∧ X.Normalized (dataMeasure f) (powerSpeed p) ∧ X.D = Ici 0 ∧
      X.StartsAt f (powerSpeed p) Z α ∧ (∀ t ∈ X.D, OriginSymmetric (X.M t).K) ∧
      ∃ (L : Surface n) (γ : ℝ), X.Cluster f (powerSpeed p) L γ ∧ OriginSymmetric L.K ∧
        0 < γ ∧ (∀ u, f u * L.h u ^ (1-p) * L.σ u = γ) ∧
        (areaMeasure n L.K).withDensity (fun u => ENNReal.ofReal (L.h u ^ (1-p))) =
          ENNReal.ofReal γ • dataMeasure f := by
  have A : EvenHypotheses (dataMeasure f) (powerSpeed p) M := by
    rcases lt_trichotomy p 0 with h|rfl|h
    · exact remark_2_2_c hp h M
    · let _ := data_finite hpos
      exact remark_2_2_b (f := f) (μ := dataMeasure f) ⟨hf,hpos,rfl⟩ M
    exact remark_2_2_a h M
  obtain ⟨X,h₀,N,hd,hI,hX,L,γ,hL,hsL⟩ :=
    theorem_2_1_geometric hn hf hpos (speed_power p) M I he hs A
  exact ⟨X,h₀,N,hd,hI,hX,L,γ,hL,hsL,hL.1,hL.2.1,hL.2.1.power_measure hpos hL.1⟩

theorem law_power (hp : 0 < p) : Approx.Law (powerSpeed p) := by
  refine ⟨(speed_power p).pos,(speed_power p).smooth.continuousOn,?_,?_⟩
  · intro s hs
    apply (intervalIntegral.intervalIntegrable_rpow' (a:=0) (b:=s) (by linarith : -1 < p-1)).congr_uIoo
    rw [uIoo_of_lt hs]
    exact fun _ ht => (inv_power ht.1.le).symm
  apply ((tendsto_rpow_atTop hp).atTop_div_const hp).congr'
  filter_upwards [eventually_gt_atTop 0] with s hs using (primitive_power hp hs).symm

theorem reciprocal_power (hp : 1 < p) {s : ℝ} (hs : 0 ≤ s) :
    reciprocal (powerSpeed p) s = s ^ (p-1) := by
  rcases hs.eq_or_lt with rfl|hs
  · rw [reciprocal_zero, Real.zero_rpow (sub_pos.mpr hp).ne']
  rw [reciprocal_of_pos _ hs,inv_power hs.le]

variable [IsFiniteMeasure μ]

/-- The general even Lᵖ-Minkowski problem for p > 0. -/
theorem theorem_2_6_power (hn : 0 < n) (hp : 0 < p)
    (hμ : ∀ v : Directions n, ¬ μ.support ⊆ {u | ⟪v.val,u.val⟫ = 0})
    (hm : ∀ U, MeasurableSet U → μ (opposite '' U) = μ U) :
    ∃ (K : Body n) (γ : ℝ), Admissible K ∧
      (fun x : Ambient n => -x) '' (K : Set (Ambient n)) = K ∧
      (∀ u, 0 < supp K u) ∧ 0 < γ ∧
      (areaMeasure n K).withDensity (fun u => ENNReal.ofReal (supp K u ^ (1-p))) =
        ENNReal.ofReal γ • μ :=
  by simpa only [powerSpeed] using theorem_2_6_even hn (law_power hp) hμ hm

/-- The general Lᵖ-Minkowski problem for p > 1. One body realizes all
orthogonal symmetries of the measure. -/
theorem theorem_2_7_power (hn : 0 < n) (hp : 1 < p)
    (hμ : ∀ v : Directions n, ¬ μ.support ⊆ {u | ⟪v.val,u.val⟫ ≤ 0}) :
    ∃ (K : Body n) (γ : ℝ), Admissible K ∧ 0 < γ ∧
      areaMeasure n K = μ.withDensity (fun u => ENNReal.ofReal (γ * supp K u ^ (p-1))) ∧
      ∀ R : Ambient n ≃ₗᵢ[ℝ] Ambient n,
        (∀ U, MeasurableSet U → μ (Newton.sphereIso R '' U) = μ U) →
          R '' (K : Set (Ambient n)) = K := by
  have hb : Tendsto (powerSpeed p) (𝓝[>] 0) atTop :=
    tendsto_rpow_neg_nhdsGT_zero (sub_neg.mpr hp)
  obtain ⟨K,γ,hK,hγ,h,hs⟩ := theorem_2_7_symmetric hn (law_power (zero_lt_one.trans hp)) hb hμ
  refine ⟨K,γ,hK,hγ,h.trans ?_,hs⟩
  apply withDensity_congr_ae
  refine ae_of_all _ fun u => ?_
  have hu : 0 ≤ supp K u := by simpa [supp] using inner_le_innerSupportFun u.val hK.1
  dsimp only
  rw [reciprocal_power hp hu]

end Orlicz
