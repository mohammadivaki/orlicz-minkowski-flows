import Orlicz.NormalizedHigherParameter
import Orlicz.NormalizedHigherAnnulus

/-! # Higher derivative estimates for (2.1)

The first two derivatives of the polar support remain in a compact
subset of the ellipticity domain. The spatial estimates for the concave
polar equation apply on every interval of fixed positive length in the
lifespan. Smoothness at the initial time covers the remaining interval.
Finally, differentiating the inverse angular map yields the estimates for
the homogeneous support of the original body.
-/

noncomputable section

open Set Metric Filter Topology MeasureTheory ConvexBody
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open ParabolicCurvature ParabolicCurvature.Analysis ParabolicCurvature.Evolution

namespace Orlicz.Nonlocal

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 850000

open Scalar LabelFlow
open DualSupport (Strict dual)
open Continuation (JetBound tube tube_open tube_fixed directionOf)

variable {n : ℕ} {f : Profile n} {ϕ : ℝ → ℝ} {μ : Measure (Directions n)} {X : Path n}

/-- Bounds on the initial interval by joint smoothness of the polar support. -/
theorem polar_initial (H : X.SmoothTime) :
    ∃ r : ℝ, 0 < r ∧ ∀ m : ℕ, ∃ C : ℝ, ∀ t ∈ Icc 0 r,
      ∀ x ∈ Metric.sphere (0 : Ambient n) 1,
        ‖iteratedFDeriv ℝ m (dual (X.M t).K.innerSupportFun) x‖ ≤ C := by
  obtain ⟨T,hT,_,g,hg,hs⟩ := extension H X.start
  have hj (r : ℝ) (hr : r ∈ Ico 0 T) : Strict (g r) := hg r hr ▸ primal_strict (X.M r)
  have hi : Icc (0 : ℝ) (T/2) ⊆ Ico 0 T :=
    fun t ht => ⟨ht.1,ht.2.trans_lt (half_lt_self hT)⟩
  refine ⟨T/2,half_pos hT,fun m => ?_⟩
  have hc : ContinuousOn
      (fun z : ℝ × Ambient n => iteratedFDeriv ℝ m (dual (g z.1)) z.2)
      (Icc 0 (T/2) ×ˢ Metric.sphere (0 : Ambient n) 1) := by
    rintro ⟨t,x⟩ ⟨ht,hx⟩
    exact (DualSupport.jet_continuous
      (DualSupport.smooth_along hs hj t (hi ht) ⟨x,hx⟩) m).continuousWithinAt
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod (isCompact_sphere _ _)).exists_bound_of_continuousOn hc
  refine ⟨C,fun t ht x hx => ?_⟩
  rw [← hg t (hi ht)]
  exact hC (t,x) ⟨ht,hx⟩

/-- Spatial derivative estimates for the polar support. -/
theorem polar_higher [IsFiniteMeasure μ] (hn : 0 < n) (d : Datum f μ) (A : Speed ϕ)
    (N : X.Normalized μ ϕ) (H : X.SmoothTime)
    (he : ∀ t ∈ X.D, ∀ u, HasDerivWithinAt (fun z => X.h z u) (X.v f ϕ t u) X.D t)
    (B : X.Controlled) (R : X.Regular) (m : ℕ) :
    JetBound (Metric.sphere (0 : Ambient n) 1) (fun t : X.D => dual (X.M t.val).K.innerSupportFun) m := by
  obtain ⟨P,E⟩ := operator_exists hn d.smooth d.pos A
  obtain ⟨L,c,hη,hc,hdc,hcl⟩ := parameter hn d A E N H he B R
  obtain ⟨K,hK,hi,hk⟩ := polar_compact hn B R
  obtain ⟨r,hr,hinit⟩ := polar_initial H
  have hsph : Metric.sphere (0:Ambient n) 1 ⊆ offZero n := fun x hx => offZero_dir ⟨x,hx⟩
  obtain ⟨Q,hQ,hQin,hQout⟩ := exists_compact_between (isCompact_sphere _ _) (offZero_open n) hsph
  refine ⟨fun t x hx => (primal_strict _).dual_strict.smooth ⟨x,hx⟩,fun j _ => ?_⟩
  obtain ⟨C,hC⟩ := hinit j
  obtain ⟨D,hD⟩ := EK.perturbed_later (rootDomain_open n) (polarSmooth hn d.smooth d.pos A)
    (polarParabolic hn d.smooth d.pos A) (polarConcave hn d.smooth d.pos A)
    hK hi hQ hQout (isCompact_sphere _ _) hQin hr L j
  refine ⟨max C D,?_⟩
  rintro ⟨b,hb⟩ x hx
  rcases le_or_gt b r with h|h
  · exact (hC b ⟨X.times hb,h⟩ x hx).trans (le_max_left _ _)
  obtain ⟨T,hT,hsub,g,hg,hs⟩ := extension H hb
  have hj (t : ℝ) (ht : t ∈ Ico 0 T) : Strict (g t) := hg t ht ▸ primal_strict (X.M t)
  have h₁ : Ioo (0:ℝ) T ⊆ X.D := Ioo_subset_Ico_self.trans hsub
  have h₂ (t) (ht : t ∈ Ioo (0:ℝ) T) (y) (hy : y ≠ (0:Ambient n)) :=
    DualSupport.smooth_off_zero hs hj (Ioo_subset_Ico_self ht) hy
  change ‖iteratedFDeriv ℝ j (dual (X.M b).K.innerSupportFun) x‖ ≤ max C D
  rw [← hg b ⟨X.times hb,hT⟩]
  refine le_trans (hD T (fun t => dual (g t)) c (fun t ht => hc _ (h₁ ht))
    (fun t ht => hdc _ (h₁ ht) ht.1) (fun t ht s hs => hcl _ (h₁ ht) _ (h₁ hs))
    h₂ ?_ ?_ ?_ b ⟨h.le,hT⟩ x hx) (le_max_right _ _)
  · intro t ht
    exact ⟨fun y hy => (h₂ t ht y hy).comp (f := fun z => (t,z)) y
      (contDiffAt_const.prodMk contDiffAt_id),fun y _ h' => DualSupport.dual_scale _ h' y⟩
  · intro t ht y
    rw [hg _ (Ioo_subset_Ico_self ht)]
    exact hk t (h₁ ht) y
  · intro t ht y
    rw [hη]
    exact polar_derivative hn d.smooth d.pos E he hsub hg hs ht y

/-- Every spatial derivative of the homogeneous support is uniformly bounded
on the fixed annulus over the full interval of the normalized flow. -/
theorem higher (hn : 0 < n) [IsFiniteMeasure μ] (d : Datum f μ) (P : Speed ϕ) (X : Path n)
    (N : X.Normalized μ ϕ) (H : X.SmoothTime)
    (he : ∀ t ∈ X.D, ∀ u, HasDerivWithinAt (fun z => X.h z u) (X.v f ϕ t u) X.D t)
    (B : X.Controlled) (R : X.Regular) (m : ℕ) :
    JetBound (tube n) (fun t : X.D => (X.M t.val).K.innerSupportFun) m := by
  obtain ⟨K,hK,hi,hk⟩ := polar_compact hn B R
  let s := fun t : X.D => dual (X.M t.val).K.innerSupportFun
  have hs (t : X.D) : Strict (s t) := (primal_strict _).dual_strict
  have hh := dual_jets (s:=s) hK hi (fun t => hk _ t.prop) hs
    (polar_higher hn d P N H he B R) m
  have hnorm : JetBound (tube n) (fun _ : X.D => fun w => ‖w‖) m :=
    tube_fixed (fun _ hw => contDiffAt_norm ℝ hw) m
  have hc : ContDiff ℝ ∞ (fun w : ℝ × ℝ => w.1 * w.2) := contDiff_fst.mul contDiff_snd
  apply ((hnorm.pair hh).smooth_comp hc).congr (tube_open n)
  intro t w _
  change (X.M t.val).K.innerSupportFun w = ‖w‖ * dual (dual (X.M t.val).K.innerSupportFun) w
  rw [dual_dual (primal_strict _),Analysis.normalize,
    ← innerSupportFun_smul_of_nonneg _ _ (norm_nonneg _),norm_smul_directionOf]

end Orlicz.Nonlocal
