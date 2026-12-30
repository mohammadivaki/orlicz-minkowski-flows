import Orlicz.CounterTimeSpace

/-! # Postcomposition on a fixed neighborhood of a parabolic Hölder field -/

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

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MetricSpace X]

structure Near (U : Set E) (F : E → ℝ) (z : HolderSpace α X E)
    (P : HolderSpace α X E → HolderSpace α X ℝ) (r L : ℝ) : Prop where
  positive : 0 < r
  constant : 0 < L
  smooth : ContDiff ℝ ∞ P
  inside : ∀ u, ‖u-z‖ ≤ r → ∀ p : X, u p ∈ U
  value : ∀ u, ‖u-z‖ ≤ r → ∀ p : X, P u p = F (u p)
  rate : ∀ u, ‖u-z‖ ≤ r → ∀ b p, fderiv ℝ P u b p = fderiv ℝ F (u p) (b p)
  derivative : ∀ u, ‖u-z‖ ≤ r → ‖fderiv ℝ P u‖ ≤ L
  variation : ∀ u, ‖u-z‖ ≤ r → ∀ v, ‖fderiv ℝ P v - fderiv ℝ P u‖ ≤ L * ‖v-u‖

theorem near_exists {U : Set E} {F : E → ℝ} {z : HolderSpace α X E}
    (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ F U) {A : Set E}
    (hA : IsCompact A) (ha : A ⊆ U) (hz : ∀ p : X, z p ∈ A) :
    ∃ (P : HolderSpace α X E → HolderSpace α X ℝ) (r L : ℝ), Near U F z P r L := by
  obtain ⟨r,hr,hU⟩ := hA.exists_cthickening_subset_open ho ha
  obtain ⟨G,hG,hc,hg⟩ := extend_smooth F (hA.cthickening (r:=r)) ho hU hf
  obtain ⟨L,hL,hP⟩ := post_exists hG hc (show 0 ≤ r + ‖z‖ by positivity)
  obtain ⟨P,hp⟩ := hP α X inferInstance
  have hh (u : HolderSpace α X E) (hu : ‖u-z‖ ≤ r) (p : X) :
      u p ∈ cthickening r A := by
    apply mem_cthickening_of_dist_le _ _ _ _ (hz p)
    rw [dist_eq_norm,← HolderSpace.sub_apply]
    exact ((u-z).norm_apply_le _).trans hu
  have hm (u : HolderSpace α X E) (hu : ‖u-z‖ ≤ r) : ‖u‖ ≤ r + ‖z‖ :=
    (norm_le_norm_sub_add u z).trans (add_le_add_left hu _)
  refine ⟨P,r,L,hr,hL,hp.smooth,fun u hu p => hU (hh u hu p),
    fun u hu p => (hp.value _ _).trans (hg _ (hh u hu p)).self_of_nhds,?_,
    fun u hu => hp.derivative u (hm u hu),fun u hu => hp.variation u (hm u hu)⟩
  intro u hu b p
  rw [hp.rate,(hg _ (hh u hu p)).fderiv_eq]

theorem uniform_post {U : Set E} {z : HolderSpace α X E}
    (ho : IsOpen U) {A : Set E}
    (hA : IsCompact A) (ha : A ⊆ U) (hz : ∀ p : X, z p ∈ A) :
    ∃ r : ℝ, 0 < r ∧ ∀ F : E → ℝ, ContDiffOn ℝ ∞ F U →
      ∃ (P : HolderSpace α X E → HolderSpace α X ℝ) (L : ℝ), Near U F z P r L := by
  obtain ⟨r,hr,hU⟩ := hA.exists_cthickening_subset_open ho ha
  refine ⟨r,hr,fun F hf => ?_⟩
  obtain ⟨G,hG,hc,hg⟩ := extend_smooth F (hA.cthickening (r:=r)) ho hU hf
  obtain ⟨L,hL,hP⟩ := post_exists hG hc (show 0 ≤ r + ‖z‖ by positivity)
  obtain ⟨P,hp⟩ := hP α X inferInstance
  have hh (u : HolderSpace α X E) (hu : ‖u-z‖ ≤ r) (p : X) :
      u p ∈ cthickening r A := by
    apply mem_cthickening_of_dist_le _ _ _ _ (hz p)
    rw [dist_eq_norm,← HolderSpace.sub_apply]
    exact ((u-z).norm_apply_le _).trans hu
  have hm (u : HolderSpace α X E) (hu : ‖u-z‖ ≤ r) : ‖u‖ ≤ r + ‖z‖ :=
    (norm_le_norm_sub_add u z).trans (add_le_add_left hu _)
  refine ⟨P,L,hr,hL,hp.smooth,fun u hu p => hU (hh u hu p),
    fun u hu p => (hp.value _ _).trans (hg _ (hh u hu p)).self_of_nhds,?_,
    fun u hu => hp.derivative u (hm u hu),fun u hu => hp.variation u (hm u hu)⟩
  intro u hu b p
  rw [hp.rate,(hg _ (hh u hu p)).fderiv_eq]

end Orlicz.Counter.Time
