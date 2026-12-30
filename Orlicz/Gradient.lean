import Orlicz.Angle
import Orlicz.Pairings
noncomputable section
open Set Filter Topology MeasureTheory ConvexBody
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
namespace Orlicz
variable {n : ℕ}
variable {ϕ Φ : ℝ → ℝ} {μ : Measure (Directions n)} {f : Profile n}


namespace Path
variable {X : Path n} {L : Surface n}

def energy (μ : Measure (Directions n)) (Φ : ℝ → ℝ) (M : Surface n) :=
  vol M.K - entropy μ Φ M

theorem energy_limit [IsFiniteMeasure μ] (hc : ContinuousOn Φ (Ioi 0)) {t : ℕ → ℝ}
    (B : X.Controlled) (ht : ∀ i, t i ∈ X.D)
    (hk : Tendsto (fun i => (X.M (t i)).K) atTop (𝓝 L.K)) :
    Tendsto (fun i => energy μ Φ (X.M (t i))) atTop (𝓝 (energy μ Φ L)) := by
  obtain ⟨a,b,ha,_,hb⟩ := B
  let G : C(ℝ,ℝ) := ⟨fun z => Φ (max a z),hc.comp_continuous
    (continuous_const.max continuous_id) (fun z => ha.trans_le (le_max_left a z))⟩
  have hh : Tendsto (fun i => X.h (t i)) atTop (𝓝 L.h) :=
    supp_cont.continuousAt.tendsto.comp hk
  have hu (i) (u) : a ≤ X.h (t i) u := (hb ⟨⟨t i,ht i⟩,u⟩).1.1
  have hl (u) : a ≤ L.h u := ge_of_tendsto
    ((continuous_eval_const u).continuousAt.tendsto.comp hh) (Eventually.of_forall fun i => hu i u)
  have he (M : Surface n) (h : ∀ u, a ≤ M.h u) :
      (∫ u, G.comp M.h u ∂μ) = entropy μ Φ M := by
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    simp [G,max_eq_right (h u)]
  unfold energy
  rw [← he L hl]
  refine (Convex.continuous_volumeReal_convexBody.continuousAt.tendsto.comp hk).sub ?_
  exact ((Approx.integral_cont μ).continuousAt.tendsto.comp
    (G.continuous_postcomp.continuousAt.tendsto.comp hh)).congr (fun i => he _ (hu i))

/-- The one-sided Łojasiewicz inequality near L, in sequential form.
We only use the inequality below the limiting energy. -/
def GradientAt (μ : Measure (Directions n)) (f : Profile n) (ϕ Φ : ℝ → ℝ) (L : Surface n) :=
  ∃ θ C : ℝ, θ ∈ Ioo (0:ℝ) 1 ∧ 0 < C ∧
    ∀ M : ℕ → Surface n, SmoothLimit atTop M L →
    ∀ᶠ i in atTop, energy μ Φ (M i) ≤ energy μ Φ L →
      (energy μ Φ L - energy μ Φ (M i)) ^ (1-θ) ≤ C * norm2 (grad f ϕ (M i))

/-- The constants may depend on the stationary hypersurface. -/
def GradientInequality (μ : Measure (Directions n)) (f : Profile n) (ϕ Φ : ℝ → ℝ) :=
  ∀ L : Surface n, Stationary f ϕ L 1 → GradientAt μ f ϕ Φ L

/-- Smooth compactness reduces the local hypothesis to a bound on a
neighborhood in the uniform norm, along the flow at large times. -/
theorem local_gradient (I : GradientAt μ f ϕ Φ L) (K : X.Precompact)
    (hu : ∀ t ∈ Ici (0:ℝ), energy μ Φ (X.M t) ≤ energy μ Φ L) :
    ∃ θ C δ T : ℝ, 0 < θ ∧ θ < 1 ∧ 0 < C ∧ 0 < δ ∧ 0 ≤ T ∧
      ∀ t, T ≤ t → dist (X.h t) L.h ≤ δ →
      (energy μ Φ L - energy μ Φ (X.M t)) ^ (1-θ) ≤ C * norm2 (grad f ϕ (X.M t)) := by
  obtain ⟨θ,C,hθ,hC,hI⟩ := I
  refine ⟨θ,C,?_⟩
  by_contra! h
  have hh (i : ℕ) := h (1/((i:ℝ)+1)) (i:ℝ) hθ.1 hθ.2 hC (by positivity) (Nat.cast_nonneg i)
  choose t ht hb hbad using hh
  have ht' : Tendsto t atTop atTop := tendsto_atTop_mono ht tendsto_natCast_atTop_atTop
  obtain ⟨M,j,hj,hM⟩ := K t ht'
  have hl : Tendsto (fun i => X.h (t i)) atTop (𝓝 L.h) :=
    tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ => dist_nonneg) hb tendsto_one_div_add_atTop_nhds_zero_nat)
  have he : M.h = L.h := tendsto_nhds_unique
    (supp_cont.continuousAt.tendsto.comp hM.2.1) (hl.comp hj.tendsto_atTop)
  have hs : M.K.innerSupportFun = L.K.innerSupportFun :=
    test_ext fun ψ => by simp only [test,he]
  have hlim : SmoothLimit atTop (X.M ∘ t ∘ j) L := by
    intro m
    have hm := hM.1 m
    rw [hs] at hm
    exact hm
  obtain ⟨i,hi⟩ := (hI _ hlim).exists
  exact (hbad (j i)).not_ge (hi (hu _ ((Nat.cast_nonneg _).trans (ht _))))

end Path
end Orlicz
