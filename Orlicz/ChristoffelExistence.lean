import Orlicz.ChristoffelDualBounds
import Orlicz.ChristoffelDualFlow
import Orlicz.ChristoffelConcavity
import Orlicz.ChristoffelControl

/-! # Step 6. Continuation and higher regularity -/

noncomputable section

open Set Filter Topology
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open ParabolicCurvature ParabolicCurvature.Analysis ParabolicCurvature.Evolution

namespace Orlicz.Christoffel

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000

variable {n k : ℕ} {a b p t T : ℝ} {F : (Fin n → ℝ) → ℝ}
    {f : Ambient n → ℝ} {P : Point n → ℝ} {u : ℝ → Ambient n → ℝ}

open Short (projection Endomorphism)
open Polar
namespace PolarFlow
variable {z : Point n}
set_option maxHeartbeats 1500000

open DualSupport (Strict ray)
open Continuation (directionOf)
variable {s : Ambient n → ℝ} {y : Directions n}

theorem estimates (hn : 0 < n) (hk : 0 < k) (H : Assumption51 F)
    (hf : PositiveSmooth f) (E : Speed k p f F P)
    (A : Spheres P a b) (hC : CurvatureControl P (rootDomain n) a) :
    Nonempty (Estimates (speed F k p f) (rootDomain n) (fun _ => a⁻¹)) := by
  obtain ⟨d,D,hd,hD,hbound⟩ := hC
  have ha := A.inner
  have hb := ha.trans A.order
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  let c := ((n:ℝ)*D)⁻¹
  let C := ((a/b)*(d*(a/b)^2))⁻¹
  have hc : 0 < c := by unfold c; positivity
  have hi := sphere (n:=n) (inv_pos.mpr ha)
  have hcpt := compactRegion_compact n b⁻¹ a⁻¹ c C
  apply estimates_of_compact (rootDomain_open n) (smooth hn H hf k p)
    hi.smooth (domain hi) (parabolic hn H hf hk p) (concave hn H hf hk p) hcpt
  · intro z hz
    have hi' := controlled_admissible (inv_pos.mpr hb) hc hz.2
    exact rootDomain_contains n z hi'.1 hi'.2.1
  intro T hT u hu S t ht y
  have hflow := flow hn H hf E hT S
  have h₀ : DualSupport.dual (u 0) = fun _ => a := by rw [hu]; exact sphere_value ha
  have hh : ContinuousOn (fun t => data (u t) y.val) (Icc 0 T) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact S.dataContinuous.comp (continuous_id.prodMk (continuous_const (y:=y)))
  have hclosed := hh.preimage_isClosed_of_isClosed isClosed_Icc hcpt.isClosed
  have hsub : Ico 0 T ⊆ Icc 0 T ∩ (fun t => data (u t) y.val) ⁻¹'
      compactRegion n b⁻¹ a⁻¹ c C := by
    intro q hq
    have hq' := Ico_subset_Icc_self hq
    obtain ⟨r,hr,hb'⟩ := hbound T hT _ h₀ hflow q hq (ray (u q) y)
    obtain ⟨hs,hx⟩ := support_bounds E A hflow h₀ hq' (ray (u q) y)
    exact ⟨hq',compact (strict S hq') ha hb hd hD hs hx hr hb'⟩
  have h' := closure_minimal hsub hclosed
  rw [closure_Ico hT.ne] at h'
  exact (h' ht).2

theorem long_time (hn : 0 < n) (hk : 0 < k) (H : Assumption51 F)
    (hf : PositiveSmooth f) (E : Speed k p f F P)
    (A : Spheres P a b) (hC : CurvatureControl P (rootDomain n) a) :
    ∃ u, u 0 = (fun _ => a⁻¹) ∧ Global (speed F k p f) (rootDomain n) u ∧
      Nonempty (Bounds (rootDomain n) (Ici 0) u) := by
  obtain ⟨B⟩ := estimates hn hk H hf E A hC
  have hi := sphere (n:=n) (inv_pos.mpr A.inner)
  obtain ⟨u,hu,h⟩ := global_existence (rootDomain_open n) (smooth hn H hf k p)
    hi.smooth (domain hi) (parabolic hn H hf hk p) (fun T _ u hu S => by
      refine ⟨B.bounds hu fun t ht => ?_⟩
      obtain ⟨b,hb,hb',S'⟩ := S.at_time ht
      exact ⟨b,hb.1,⟨ht.1,hb'.le⟩,S'⟩)
  exact ⟨u,hu,h,⟨B.bounds hu (fun t ht =>
    ⟨t+1,add_pos_of_nonneg_of_pos ht one_pos,⟨ht,(lt_add_one _).le⟩,
      h _ (add_pos_of_nonneg_of_pos ht one_pos)⟩)⟩⟩

end PolarFlow

end Orlicz.Christoffel
