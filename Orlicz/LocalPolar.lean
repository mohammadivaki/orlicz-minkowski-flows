import Orlicz.LocalPolarFlow
import Orlicz.ChristoffelDualBounds

/-! # Long-time existence of the scalar flow (2.3)

The initial support is smooth and strictly convex. We assume uniform
positive lower and upper bounds on the support, the radial distance
and the principal radii along finite intervals. These bounds put the
polar jets in a compact subset of the domain of ellipticity. Concavity
of the polar operator yields the higher derivative estimates used for
continuation.
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open ParabolicCurvature ParabolicCurvature.Analysis ParabolicCurvature.Evolution

namespace Orlicz.Scalar

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 650000

variable {n : ℕ} {a b t T : ℝ} {f : Profile n} {ϕ : ℝ → ℝ}
    {P : Point n → ℝ} {s : Ambient n → ℝ} {u : ℝ → Ambient n → ℝ}

open Christoffel.PolarFlow
open DualSupport (Strict ray)
open Continuation (directionOf)


/-- Uniform estimates on each finite interval, with the same constants
for all intervals. The upper endpoint is excluded. -/
def Control (P : Point n → ℝ) (s : Ambient n → ℝ) : Prop :=
  ∃ a b d D : ℝ, 0 < a ∧ 0 < b ∧ 0 < d ∧ 0 < D ∧
  ∀ T : ℝ, 0 < T → ∀ u, u 0 = Analysis.normalize s →
    Analysis.Flow P (rootDomain n) (Icc 0 T) u → ∀ t ∈ Ico 0 T, ∀ x : Directions n,
    u t x.val ∈ Icc a b ∧ ‖position (data (u t) x.val)‖ ∈ Icc a b ∧
    ∃ r, Radii (data (u t) x.val) r ∧ ∀ i, r i ∈ Icc d D

theorem polarEstimates (hn : 0 < n) (hf : Paper.Smooth f) (hp : ∀ u, 0 < f u)
    (A : Orlicz.Speed ϕ) (E : Operator f ϕ P) (hs : Strict s)
    (C : Control P s) :
    Nonempty (Estimates (polarSpeed f ϕ) (rootDomain n) (DualSupport.dual s)) := by
  obtain ⟨a,b,d,D,ha,hb,hd,hD,hbound⟩ := C
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  let c := ((n:ℝ)*D)⁻¹
  let L := ((a/b)*(d*(a/b)^2))⁻¹
  have hc : 0 < c := by unfold c; positivity
  have hi := hs.dual_strict
  have hcpt := compactRegion_compact n b⁻¹ a⁻¹ c L
  apply estimates_of_compact (rootDomain_open n) (polarSmooth hn hf hp A)
    hi.smooth (domain hi) (polarParabolic hn hf hp A) (polarConcave hn hf hp A) hcpt
  · intro z hz
    have hi' := controlled_admissible (inv_pos.mpr hb) hc hz.2
    exact rootDomain_contains n z hi'.1 hi'.2.1
  intro T hT u hu S t ht y
  have hflow := primal_flow hn hf hp A E hT S
  have h₀ : DualSupport.dual (u 0) = Analysis.normalize s := by
    rw [hu,dual_normalize,dual_dual hs]
  have hh : ContinuousOn (fun t => data (u t) y.val) (Icc 0 T) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact S.dataContinuous.comp (continuous_id.prodMk (continuous_const (y:=y)))
  have hclosed := hh.preimage_isClosed_of_isClosed isClosed_Icc hcpt.isClosed
  have hsub : Ico 0 T ⊆ Icc 0 T ∩ (fun t => data (u t) y.val) ⁻¹'
      compactRegion n b⁻¹ a⁻¹ c L := by
    intro q hq
    have hq' := Ico_subset_Icc_self hq
    obtain ⟨hh',hx,r,hr,hb'⟩ := hbound T hT _ h₀ hflow q hq (ray (u q) y)
    exact ⟨hq',compact (strict S hq') ha hb hd hD hh' hx hr hb'⟩
  have h' := closure_minimal hsub hclosed
  rw [closure_Ico hT.ne] at h'
  exact (h' ht).2

/-- Long-time existence in Gauss coordinates and uniform estimates of
all orders for the polar support. -/
theorem global (hn : 0 < n) (hf : Paper.Smooth f) (hp : ∀ u, 0 < f u)
    (A : Orlicz.Speed ϕ) (E : Operator f ϕ P) (hs : Strict s)
    (C : Control P s) :
    ∃ v, DualSupport.dual (v 0) = Analysis.normalize s ∧
      Global P (rootDomain n) (fun t => DualSupport.dual (v t)) ∧
      Global (polarSpeed f ϕ) (rootDomain n) v ∧ Nonempty (Bounds (rootDomain n) (Ici 0) v) := by
  obtain ⟨B⟩ := polarEstimates hn hf hp A E hs C
  have hi := hs.dual_strict
  obtain ⟨v,hv,h⟩ := global_existence (rootDomain_open n) (polarSmooth hn hf hp A)
    hi.smooth (domain hi) (polarParabolic hn hf hp A) (fun T _ u hu S => by
      refine ⟨B.bounds hu fun t ht => ?_⟩
      obtain ⟨b,hb,hb',S'⟩ := S.at_time ht
      exact ⟨b,hb.1,⟨ht.1,hb'.le⟩,S'⟩)
  have h₀ : DualSupport.dual (v 0) = Analysis.normalize s := by
    rw [hv,dual_normalize,dual_dual hs]
  have hS : Global P (rootDomain n) (fun t => DualSupport.dual (v t)) :=
    fun T hT => primal_flow hn hf hp A E hT (h T hT)
  exact ⟨v,h₀,hS,h,⟨B.bounds hv (fun t ht =>
    ⟨t+1,add_pos_of_nonneg_of_pos ht one_pos,⟨ht,(lt_add_one _).le⟩,
      h _ (add_pos_of_nonneg_of_pos ht one_pos)⟩)⟩⟩

theorem global_exists (hn : 0 < n) (hf : Paper.Smooth f) (hp : ∀ u, 0 < f u)
    (A : Orlicz.Speed ϕ) (hs : Strict s)
    (C : ∀ P, Operator f ϕ P → Control P s) :
    ∃ P, Operator f ϕ P ∧ ∃ v, DualSupport.dual (v 0) = Analysis.normalize s ∧
      Global P (rootDomain n) (fun t => DualSupport.dual (v t)) ∧
      Global (polarSpeed f ϕ) (rootDomain n) v ∧ Nonempty (Bounds (rootDomain n) (Ici 0) v) := by
  obtain ⟨P,E⟩ := operator_exists hn hf hp A
  exact ⟨P,E,global hn hf hp A E hs (C P E)⟩

end Orlicz.Scalar
