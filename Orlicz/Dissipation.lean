import Orlicz.Geometry
noncomputable section
open Set Filter Topology MeasureTheory ConvexBody
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
namespace Orlicz
variable {n : ℕ}
variable {ϕ Φ : ℝ → ℝ} {μ : Measure (Directions n)} {f : Profile n}

structure Datum (f : Profile n) (μ : Measure (Directions n)) : Prop where
  smooth : Paper.Smooth f
  pos : ∀ u, 0 < f u
  density : μ = (area n).withDensity (fun u => ENNReal.ofReal (1 / f u))

structure Speed (ϕ : ℝ → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ ϕ (Ioi 0)
  pos : ∀ s, 0 < s → 0 < ϕ s

def moment (μ : Measure (Directions n)) (ϕ : ℝ → ℝ) (M : Surface n) :=
  ∫ u, M.h u / ϕ (M.h u) ∂μ

def entropy (μ : Measure (Directions n)) (Φ : ℝ → ℝ) (M : Surface n) :=
  ∫ u, Φ (M.h u) ∂μ

def zeta (μ : Measure (Directions n)) (ϕ : ℝ → ℝ) (M : Surface n) :=
  ((n:ℝ) + 1) * vol M.K / moment μ ϕ M

def velocity (f : Profile n) (ϕ : ℝ → ℝ) (M : Surface n) (η : ℝ) (u : Directions n) :=
  f u * M.h u * ϕ (M.h u) * M.σ u - η * M.h u

def variation (μ : Measure (Directions n)) (f : Profile n) (M : Surface n)
    (v : Directions n → ℝ) := ∫ u, f u * M.σ u * v u ∂μ

def flux (μ : Measure (Directions n)) (ϕ : ℝ → ℝ) (M : Surface n)
    (v : Directions n → ℝ) := ∫ u, v u / ϕ (M.h u) ∂μ

def dissipation (μ : Measure (Directions n)) (ϕ : ℝ → ℝ) (M : Surface n)
    (v : Directions n → ℝ) := ∫ u, v u ^ 2 / (M.h u * ϕ (M.h u)) ∂μ

theorem Speed.comp (P : Speed ϕ) (M : Surface n) :
    Continuous (fun u => ϕ (M.h u)) :=
  P.smooth.continuousOn.comp_continuous M.h.continuous (fun u => M.pos u)

theorem Speed.vcont (P : Speed ϕ) (M : Surface n) (η : ℝ) :
    Continuous (velocity f ϕ M η) :=
  (((f.continuous.mul M.h.continuous).mul (P.comp M)).mul M.σ.continuous).sub
    (continuous_const.mul M.h.continuous)

theorem cint {S : Type} [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]
    [CompactSpace S] {ν : Measure S} [IsFiniteMeasure ν] {g : S → ℝ}
    (h : Continuous g) : Integrable g ν :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

variable [IsFiniteMeasure μ]

theorem moment_pos [μ.IsOpenPosMeasure] (P : Speed ϕ) (M : Surface n) :
    0 < moment μ ϕ M := by
  obtain ⟨v⟩ := directions_nonempty n
  exact (M.h.continuous.div (P.comp M) (fun u => (P.pos _ (M.pos u)).ne')).integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (HasCompactSupport.of_compactSpace _) (fun u => (div_pos (M.pos u) (P.pos _ (M.pos u))).le)
    (show M.h v / ϕ (M.h v) ≠ 0 from (div_pos (M.pos v) (P.pos _ (M.pos v))).ne')

theorem eq_3_3 [μ.IsOpenPosMeasure] (P : Speed ϕ) (M : Surface n)
    (hv : (∫ u, f u * M.h u * M.σ u ∂μ) = ((n:ℝ)+1) * vol M.K) :
    flux μ ϕ M (velocity f ϕ M (zeta μ ϕ M)) = 0 := by
  let η := zeta μ ϕ M
  have he (u) : velocity f ϕ M η u / ϕ (M.h u) =
      f u * M.h u * M.σ u - η * (M.h u / ϕ (M.h u)) := by
    have := (P.pos _ (M.pos u)).ne'
    unfold velocity
    field_simp
  unfold flux
  change (∫ u, velocity f ϕ M η u / ϕ (M.h u) ∂μ) = 0
  simp_rw [he]
  rw [integral_sub (f := fun u => f u * M.h u * M.σ u) (g := fun u => η * (M.h u / ϕ (M.h u))) (cint ((f.continuous.mul M.h.continuous).mul M.σ.continuous))
    (cint (continuous_const.mul (M.h.continuous.div (P.comp M) fun u => (P.pos _ (M.pos u)).ne'))),
    integral_const_mul, hv]
  exact sub_eq_zero.mpr (div_mul_cancel₀ _ (moment_pos (μ := μ) P M).ne').symm

theorem eq_3_5_general (P : Speed ϕ) (M : Surface n) (η : ℝ) :
    let v := velocity f ϕ M η
    variation μ f M v - η * flux μ ϕ M v = dissipation μ ϕ M v := by
  intro v
  have hc : Continuous v := P.vcont M η
  unfold variation flux dissipation
  rw [← integral_const_mul, ← integral_sub (f := fun u => f u * M.σ u * v u) (g := fun u => η * (v u / ϕ (M.h u))) (cint ((f.continuous.mul M.σ.continuous).mul hc))
    (cint (continuous_const.mul (hc.div (P.comp M) fun u => (P.pos _ (M.pos u)).ne')))]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  have hp := (P.pos _ (M.pos u)).ne'
  have hh := (M.pos u).ne'
  dsimp [v, velocity]
  field_simp

theorem eq_3_4 [μ.IsOpenPosMeasure] (P : Speed ϕ) (M : Surface n)
    (hv : (∫ u, f u * M.h u * M.σ u ∂μ) = ((n:ℝ)+1) * vol M.K) :
    variation μ f M (velocity f ϕ M (zeta μ ϕ M)) =
      dissipation μ ϕ M (velocity f ϕ M (zeta μ ϕ M)) := by
  simpa only [eq_3_3 P M hv, mul_zero, sub_zero] using
    eq_3_5_general (μ := μ) (f := f) P M (zeta μ ϕ M)

theorem eq_3_5 (P : Speed ϕ) (M : Surface n) :
    let v := velocity f ϕ M 1
    variation μ f M v - flux μ ϕ M v = dissipation μ ϕ M v := by
  simpa only [one_mul] using eq_3_5_general (μ := μ) (f := f) P M 1

omit [IsFiniteMeasure μ] in
theorem dissipation_nonneg (P : Speed ϕ) (M : Surface n) (v : Directions n → ℝ) :
    0 ≤ dissipation μ ϕ M v :=
  integral_nonneg fun u => div_nonneg (sq_nonneg _) (mul_pos (M.pos u) (P.pos _ (M.pos u))).le

theorem lemma_3_2_equality [μ.IsOpenPosMeasure] (P : Speed ϕ) (M : Surface n) (η : ℝ) :
    dissipation μ ϕ M (velocity f ϕ M η) = 0 ↔ Stationary f ϕ M η := by
  let w := fun u => M.h u * ϕ (M.h u)
  have hw (u) : 0 < w u := mul_pos (M.pos u) (P.pos _ (M.pos u))
  have hc : Continuous (fun u => velocity f ϕ M η u ^ 2 / w u) := ((P.vcont (f := f) M η).pow 2).div (M.h.continuous.mul (P.comp M))
    fun u => (hw u).ne'
  unfold dissipation
  rw [integral_eq_zero_iff_of_nonneg (fun u => div_nonneg (sq_nonneg _) (hw u).le)
    (cint hc), hc.ae_eq_iff_eq μ continuous_zero, funext_iff]
  apply forall_congr'
  intro u
  change velocity f ϕ M η u ^ 2 / w u = 0 ↔ _
  rw [div_eq_zero_iff, or_iff_left (hw u).ne', pow_eq_zero_iff (by decide : 2 ≠ 0)]
  have hid : velocity f ϕ M η u = M.h u * (f u * ϕ (M.h u) * M.σ u - η) := by
    unfold velocity
    ring
  rw [hid, mul_eq_zero, or_iff_right (M.pos u).ne', sub_eq_zero]
end Orlicz
