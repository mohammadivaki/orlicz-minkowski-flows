import Orlicz.Dissipation
import Orlicz.ApproxMeasure
noncomputable section
open Set Filter Topology MeasureTheory ConvexBody
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
namespace Orlicz
variable {n : ℕ}
variable {ϕ Φ : ℝ → ℝ} {μ : Measure (Directions n)} {f : Profile n}


theorem support_integral (K : Body n) :
    (∫ u, supp K u ∂areaMeasure n K) = ((n:ℝ)+1) * vol K := by
  have he := Introduction.mixed_quermass_integral K K (Nat.zero_le n)
  rw [mixedQuermassintegral_self,quermassintegralMixed_zero (by omega), Nat.sub_zero] at he
  change (∫ u, supp K u ∂areaMeasure n K) = _
  unfold vol
  rw [he, mul_inv_cancel_left₀ (by positivity : (n:ℝ)+1 ≠ 0)]
  rfl

theorem volume_positive (M : Surface n) : 0 < vol M.K :=
  ENNReal.toReal_pos (ne_of_gt ((isOpen_interior.measure_pos volume ⟨0,M.origin⟩).trans_le (measure_mono interior_subset))) M.K.isCompact.measure_ne_top

theorem Surface.sigma_pos (M : Surface n) (u) : 0 < M.σ u :=
  (pk_pos le_rfl (M.principal u).1).trans_eq (M.density u)

theorem Datum.integrate (d : Datum f μ) (g : Directions n → ℝ) :
    (∫ u, g u ∂μ) = ∫ u, (1 / f u) * g u ∂area n := by
  rw [d.density, integral_withDensity_eq_integral_toReal_smul
    (show Continuous (fun u => 1 / f u) from continuous_const.div f.continuous (fun u => (d.pos u).ne')).measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (one_div_pos.mpr (d.pos u)).le, smul_eq_mul]

theorem Surface.integrate (M : Surface n) (g : Directions n → ℝ) :
    (∫ u, g u ∂areaMeasure n M.K) = ∫ u, M.σ u * g u ∂Spherical.area n := by
  rw [M.area, integral_withDensity_eq_integral_toReal_smul M.σ.continuous.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (M.sigma_pos u).le, smul_eq_mul]

theorem Datum.volume (d : Datum f μ) (M : Surface n) :
    (∫ u, f u * M.h u * M.σ u ∂μ) = ((n:ℝ)+1) * vol M.K := by
  rw [d.integrate, ← support_integral, M.integrate]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  have := (d.pos u).ne'
  change 1 / f u * (f u * M.h u * M.σ u) = M.σ u * M.h u
  field_simp

def WeakSolution (μ : Measure (Directions n)) (ϕ : ℝ → ℝ) (K : Body n) (γ : ℝ) :=
  ∀ ψ : Profile n, (∫ u, ψ u ∂areaMeasure n K) =
    γ * ∫ u, ψ u * (1 / ϕ (supp K u)) ∂μ

theorem Stationary.weak {M : Surface n} {γ : ℝ} (s : Stationary f ϕ M γ)
    (d : Datum f μ) (P : Speed ϕ) : WeakSolution μ ϕ M.K γ := by
  intro ψ
  rw [M.integrate, d.integrate, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  have h := (d.pos u).ne'
  have k := (P.pos _ (M.pos u)).ne'
  rw [← s u]
  change M.σ u * ψ u = f u * ϕ (M.h u) * M.σ u * (1 / f u * (ψ u * (1 / ϕ (M.h u))))
  field_simp

theorem WeakSolution.balance {K : Body n} {γ : ℝ} (s : WeakSolution μ ϕ K γ) :
    ((n:ℝ)+1) * vol K = γ * ∫ u, supp K u / ϕ (supp K u) ∂μ := by
  simpa only [support_integral, ← div_eq_mul_one_div] using s (supp K)

theorem Datum.openPos (d : Datum f μ) : μ.IsOpenPosMeasure := by
  constructor
  intro U hU hne
  rw [Ne, d.density, withDensity_apply_eq_zero
    (show Continuous (fun u => 1 / f u) from continuous_const.div f.continuous (fun u => (d.pos u).ne')).measurable.ennreal_ofReal]
  simpa [d.pos] using
    (hU.measure_pos (area n) hne).ne'

end Orlicz
