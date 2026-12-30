import Orlicz.FirstVariation
import Orlicz.Angle
noncomputable section
open Set Filter Topology MeasureTheory ConvexBody
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
namespace Orlicz
variable {n : ℕ}
variable {ϕ Φ : ℝ → ℝ} {μ : Measure (Directions n)} {f : Profile n}

namespace Path
variable {X : Path n} {L : Surface n}

def test (ψ : Profile n) (M : Surface n) := ∫ u, ψ u * M.h u ∂area n

set_option maxHeartbeats 600000 in
theorem test_limit {M : ℕ → Surface n}
    (hk : Tendsto (fun i => (M i).K) atTop (𝓝 L.K)) (ψ : Profile n) :
    Tendsto (fun i => test ψ (M i)) atTop (𝓝 (test ψ L)) := by
  have hh : Tendsto (fun i => (M i).h) atTop (𝓝 L.h) := supp_cont.continuousAt.tendsto.comp hk
  have hp : Tendsto (fun i => ψ * (M i).h) atTop (𝓝 (ψ * L.h)) :=
    (tendsto_const_nhds (x := ψ)).mul hh
  change Tendsto (fun i => ∫ u, (ψ * (M i).h) u ∂area n) atTop (𝓝 (∫ u, (ψ * L.h) u ∂area n))
  exact (Approx.integral_cont (area n)).continuousAt.tendsto.comp hp

theorem test_deriv (H : X.SmoothTime) (P : Speed ϕ)
    (he : ∀ t ∈ X.D, ∀ u, HasDerivWithinAt (fun z => X.h z u) (X.v f ϕ t u) X.D t)
    (ψ : Profile n) (t : ℝ) (ht : t ∈ X.D) :
    HasDerivWithinAt (fun z => test ψ (X.M z)) (∫ u, ψ u * X.v f ϕ t u ∂area n) X.D t := by
  let F (z : ℝ) : Profile n := ψ * X.h z
  let G (z : ℝ) : Profile n := ⟨fun u => ψ u * X.v f ϕ z u,
    ψ.continuous.mul (P.vcont (X.M z) (X.η z))⟩
  have hc : Continuous (fun z : X.D => G z.val) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact (ψ.continuous.comp continuous_snd).mul (H.velocity_cont he)
  have h := derivative_of_pointwise X.interval F G hc
    (fun z hz u => (he z hz u).const_mul (ψ u)) t ht
  exact (integrate (area n)).hasFDerivAt.comp_hasDerivWithinAt t h

theorem test_ext {M : Surface n} (he : ∀ ψ, test ψ M = test ψ L) :
    M.K.innerSupportFun = L.K.innerSupportFun := by
  let ψ := M.h - L.h
  have hc : Continuous (fun u => ψ u ^ 2) := ψ.continuous.pow _
  have hz : (∫ u, ψ u ^ 2 ∂area n) = 0 := by
    rw [← sub_eq_zero.mpr (he ψ),test,test,← integral_sub (f := fun u => ψ u * M.h u) (g := fun u => ψ u * L.h u)
      (cint (ψ.continuous.mul M.h.continuous)) (cint (ψ.continuous.mul L.h.continuous))]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    dsimp only
    rw [sq,← mul_sub]
    rfl
  rw [integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) (cint hc),
    hc.ae_eq_iff_eq (area n) continuous_zero,funext_iff] at hz
  have hs (u : Directions n) : M.h u = L.h u := sub_eq_zero.mp
    ((pow_eq_zero_iff (by decide : 2 ≠ 0)).mp (show ψ u ^ 2 = 0 from hz u))
  funext x
  by_cases hx : x = 0
  · simp [hx, innerSupportFun_zero]
  have hu : M.K.innerSupportFun (dir x hx).val = L.K.innerSupportFun (dir x hx).val := hs _
  calc
    _ = ‖x‖ * M.K.innerSupportFun (dir x hx).val := by
      rw [← innerSupportFun_smul_of_nonneg _ _ (norm_nonneg _),dir_eq]
    _ = _ := by rw [hu, ← innerSupportFun_smul_of_nonneg _ _ (norm_nonneg _),dir_eq]

theorem smooth_of_tests (K : X.Precompact)
    (h : ∀ ψ, Tendsto (fun z => test ψ (X.M z)) atTop (𝓝 (test ψ L))) :
    SmoothLimit atTop X.M L := by
  intro m
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  by_contra hn
  rw [eventually_atTop] at hn
  push Not at hn
  choose t ht x hx hb using fun i : ℕ => hn i
  have ht' : Tendsto t atTop atTop := tendsto_atTop_mono ht tendsto_natCast_atTop_atTop
  obtain ⟨M,j,hj,hM⟩ := K t ht'
  have hu : M.K.innerSupportFun = L.K.innerSupportFun :=
    test_ext fun ψ => tendsto_nhds_unique
      (test_limit (M := X.M ∘ t ∘ j) hM.2.1 ψ) ((h ψ).comp (ht'.comp hj.tendsto_atTop))
  have hs := hM.1 m
  rw [hu, Metric.tendstoUniformlyOn_iff] at hs
  obtain ⟨i,hi⟩ := (hs ε hε).exists
  exact (hb (j i)).not_gt (hi (x (j i)) (hx _))

end Path
end Orlicz
