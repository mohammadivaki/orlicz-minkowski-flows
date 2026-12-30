import ChristoffelMinkowski.Variation
import Orlicz.CounterTimeSpace
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-! # Smooth approximation of spherical jets up to order two -/

noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff NNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical ChristoffelMinkowski.Short
open TauCeti TauCeti.ParabolicSpaceTime
open ParabolicCurvature.Analysis

namespace Orlicz.Counter.Time

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000

attribute [local instance] derivativesGroup derivativesSpace bilinearGroup bilinearSpace
  dualGroup dualSpace derivativesFinite

variable {α : ℝ≥0} {T : ℝ} {n : ℕ}


open MeasureTheory ContinuousLinearMap
open scoped Convolution

variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y]

private def bump (E : Type) [NormedAddCommGroup E] (i : ℕ) : ContDiffBump (0 : E) :=
  ⟨1 / (i+1:ℝ) / 2,1 / (i+1:ℝ),by positivity,half_lt_self (by positivity)⟩

private def mollify (ν : Measure E) (i : ℕ) (g : E → Y) : E → Y :=
  (bump E i).normed ν ⋆[lsmul ℝ ℝ, ν] g

omit [CompleteSpace Y] in
private theorem mollify_deriv (ν : Measure E) [ν.IsAddHaarMeasure] (i : ℕ)
    {g : E → Y} (hc : HasCompactSupport g) (hg : ContDiff ℝ 1 g) :
    fderiv ℝ (mollify ν i g) = mollify ν i (fderiv ℝ g) := by
  funext x
  exact (hc.hasFDerivAt_convolution_right (lsmul ℝ ℝ)
    ((bump E i).integrable_normed (μ:=ν)).locallyIntegrable hg x).fderiv

private theorem mollify_limit (ν : Measure E) [ν.IsAddHaarMeasure]
    {g : E → Y} (hg : Continuous g) {x : E}
    {ι : Type} {l : Filter ι} {i : ι → ℕ} {u : ι → E}
    (hi : Tendsto i l atTop) (hu : Tendsto u l (𝓝 x)) :
    Tendsto (fun j => mollify ν (i j) g (u j)) l (𝓝 (g x)) := by
  exact ContDiffBump.convolution_tendsto_right (φ := fun j => bump E (i j))
    (g := fun _ => g) (μ:=ν) (tendsto_one_div_add_atTop_nhds_zero_nat.comp hi)
    (Eventually.of_forall fun _ => hg.aestronglyMeasurable) ((hg.tendsto x).comp tendsto_snd) hu

theorem compact_extension {w : Ambient n → ℝ}
    (hw : ∀ u : Directions n, ContDiffAt ℝ 2 w u.val) :
    ∃ v, ContDiff ℝ 2 v ∧ HasCompactSupport v ∧ ∀ u : Directions n, v =ᶠ[𝓝 u.val] w := by
  let U := {x | ContDiffAt ℝ 2 w x}
  have ho : IsOpen U := isOpen_iff_mem_nhds.mpr fun _ h =>
    ContDiffAt.eventually h (by decide)
  have hc : ContDiffOn ℝ 2 w U := fun _ h => ContDiffAt.contDiffWithinAt h
  obtain ⟨ψ,hψ,_,he,hc',hs⟩ := (isCompact_sphere (0:Ambient n) 1).exists_contDiff_cutoff_eventuallyEq_one
    ho (fun x hx => hw ⟨x,hx⟩)
  refine ⟨fun x => ψ x • w x,hc.contDiff_smul_of_tsupport_subset ho
    ((hψ.of_le (by simp)).contDiffOn) hs,hc'.smul_right,fun x => ?_⟩
  filter_upwards [he _ x.prop] with y hy
  rw [hy,one_smul]

theorem jet_approx {w : Ambient n → ℝ}
    (hw : ∀ u : Directions n, ContDiffAt ℝ 2 w u.val) :
    ∃ v : ℕ → Ambient n → ℝ, (∀ i, Newton.Smooth (v i)) ∧ ∀ u : Directions n,
      Tendsto (fun z : ℕ × Directions n => jet (v z.1) z.2.val)
        (atTop ×ˢ 𝓝 u) (𝓝 (jet w u.val)) := by
  obtain ⟨g,hg,hc,he⟩ := compact_extension hw
  let v (i : ℕ) := mollify volume i g
  have hv (i : ℕ) : ContDiff ℝ ∞ (v i) :=
    (bump _ i).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
      (bump _ i).contDiff_normed hg.continuous.locallyIntegrable
  refine ⟨v,fun i _ => (hv i).contDiffAt,fun u => ?_⟩
  let l := (atTop : Filter ℕ) ×ˢ 𝓝 u
  have hi : Tendsto Prod.fst l atTop := tendsto_fst
  have hu : Tendsto (fun z : ℕ × Directions n => z.2.val) l (𝓝 u.val) :=
    (continuous_subtypeVal.tendsto _).comp tendsto_snd
  have h₀ := hg.of_le (show (1 : WithTop ℕ∞) ≤ 2 by decide)
  have h₁ := hg.fderiv_right (m:=1) (by decide)
  have h₂ := h₁.continuous_fderiv (by decide)
  have hL : Tendsto (fun z : ℕ × Directions n => jet (v z.1) z.2.val) l (𝓝 (jet g u.val)) := by
    simp only [jet,v,mollify_deriv volume _ hc h₀,mollify_deriv volume _ (hc.fderiv ℝ) h₁]
    exact (mollify_limit volume hg.continuous hi hu).prodMk_nhds
      ((mollify_limit volume h₁.continuous hi hu).prodMk_nhds (mollify_limit volume h₂ hi hu))
  have hh : jet g u.val = jet w u.val := by
    unfold jet
    rw [(he u).eq_of_nhds,(he u).fderiv.eq_of_nhds,(he u).fderiv.fderiv.eq_of_nhds]
  rw [hh] at hL
  exact hL

theorem smooth_approx {w : Ambient n → ℝ}
    (hw : ∀ u : Directions n, ContDiffAt ℝ 2 w u.val) :
    ∃ v : ℕ → Ambient n → ℝ, (∀ i, Newton.Smooth (v i)) ∧ ∀ u : Directions n,
      Tendsto (fun z : ℕ × Directions n => delta (v z.1) z.2.val)
        (atTop ×ˢ 𝓝 u) (𝓝 (delta w u.val)) := by
  obtain ⟨v,hv,hL⟩ := jet_approx hw
  refine ⟨v,hv,fun u => ?_⟩
  have hu : Tendsto (fun z : ℕ × Directions n => z.2.val) (atTop ×ˢ 𝓝 u) (𝓝 u.val) :=
    (continuous_subtypeVal.tendsto _).comp tendsto_snd
  have hh' : Continuous (fun z : Ambient n × Derivatives n => lift z.1 z.2) :=
    ((lift_cd n).continuous.comp continuous_fst).clm_apply continuous_snd
  have hl := (hh'.tendsto (u.val,jet w u.val)).comp (hu.prodMk_nhds (hL u))
  simpa only [Function.comp_def,ParabolicCurvature.Analysis.delta] using hl

theorem integral_limit {X : Type} [MeasurableSpace X] [MetricSpace X] [BorelSpace X]
    [CompactSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {A : ℕ → X → ℝ} {a : X → ℝ}
    (hA : ∀ i, Continuous (A i)) (ha : Continuous a)
    (ht : ∀ u : X, Tendsto (fun z : ℕ × X => A z.1 z.2)
      (atTop ×ˢ 𝓝 u) (𝓝 (a u))) :
    Tendsto (fun i => ∫ u, A i u ∂μ) atTop (𝓝 (∫ u, a u ∂μ)) := by
  have ht' : Tendsto (fun i => (⟨A i,hA i⟩ : C(X,ℝ))) atTop (𝓝 ⟨a,ha⟩) := by
    rw [ContinuousMap.tendsto_iff_tendstoUniformly,
      ← tendstoLocallyUniformly_iff_tendstoUniformly_of_compactSpace,
      tendstoLocallyUniformly_iff_forall_tendsto]
    exact fun u => (((ha.tendsto u).comp tendsto_snd).prodMk_nhds (ht u)).mono_right
      (nhds_le_uniformity _)
  have hh := ((integrate μ).continuous.tendsto _).comp ht'
  simpa only [integrate,Function.comp_def,LinearMap.coe_mk,LinearMap.mkContinuous_apply,AddHom.coe_mk,ContinuousMap.coe_mk] using hh

end Orlicz.Counter.Time
