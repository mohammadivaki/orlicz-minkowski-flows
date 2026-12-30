import Orlicz.ChristoffelDualOperator
import Orlicz.ChristoffelDualGeometry

/-! # The polar support equation and the flow (5.2) -/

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

theorem sphere (ha : 0 < a) : Strict (fun _ : Ambient n => a) :=
  ⟨fun _ => contDiffAt_const,fun x => (ball_mem (rootDomain_contains n) ha x).2⟩

theorem sphere_value (ha : 0 < a) :
    DualSupport.dual (fun _ : Ambient n => a⁻¹) = fun _ => a := by
  let s : Ambient n → ℝ := fun _ => a⁻¹
  have hs : Strict s := sphere (inv_pos.mpr ha)
  funext v
  change DualSupport.dual s v = a
  rw [DualSupport.radial]
  obtain ⟨y,hy⟩ := hs.bijective.2 (directionOf v)
  rw [← hy,hs.value,← point,constant_position,norm_smul,unit_norm,mul_one,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr ha),inv_inv]

theorem relation (hn : 0 < n) (H : Assumption51 F) (E : Speed k p f F P)
    (hs : Strict s) (hR : ∀ v, s v = s (directionOf v).val) (y : Directions n) :
    P (data (DualSupport.dual s) (ray s y).val) =
      -(DualSupport.dual s (ray s y).val / s y.val) * speed F k p f (data s y.val) := by
  let w := ray s y
  obtain ⟨B,hB,hb⟩ := hs.dual_strict.model
  have hr : Radii (data (DualSupport.dual s) w.val) (B.radii w) :=
    hB ▸ data_radii B hb w
  have he := spectral hn H hs hR (y:=y) hr
  have hx : x (data s y.val) = (ray s y).val := by rw [x,point,hs.angle]
  have hh : h (data s y.val) = DualSupport.dual s (ray s y).val := by rw [h,point,hs.value]
  have hw := hs.dual_pos w
  have hy := hs.pos y
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hq : ((n:ℝ) * (normalized F (B.radii w))⁻¹)⁻¹ = F (B.radii w) := by
    rw [normalized,mul_inv,inv_inv,inv_mul_cancel_left₀ hn'.ne']
  rw [E.value _ (domain hs.dual_strict _) _ hr (unit_norm _),speed,hx,hh,he,hq]
  change f w.val * DualSupport.dual s w.val ^ ((2:ℝ)-p) * F (B.radii w) ^ k -
    DualSupport.dual s w.val = -(DualSupport.dual s w.val / s y.val) *
      (s y.val - s y.val * f w.val * DualSupport.dual s w.val ^ (1-p) * F (B.radii w) ^ k)
  rw [show (2:ℝ)-p = 1-p+1 by ring,Real.rpow_add_one hw.ne']
  field_simp
  ring

theorem strict (S : Analysis.Flow P (rootDomain n) (Icc 0 T) u) (ht : t ∈ Icc 0 T) :
    Strict (u t) :=
  ⟨S.smooth ht,fun y => (S.eqn _ ht y).1.2⟩

theorem flow (hn : 0 < n) (H : Assumption51 F) (hf : PositiveSmooth f)
    (E : Speed k p f F P) (hT : 0 < T)
    (S : Analysis.Flow (speed F k p f) (rootDomain n) (Icc 0 T) u) :
    Analysis.Flow P (rootDomain n) (Icc 0 T) (fun t => DualSupport.dual (u t)) := by
  obtain ⟨g,hg,hgu⟩ := S.extension hT (rootDomain_open n) (smooth hn H hf k p)
  have hj : ∀ t ∈ Icc 0 T, Strict (g t) := by
    intro t ht
    rw [hgu ht]
    exact strict S ht
  suffices hh : Analysis.Flow P (rootDomain n) (Icc 0 T) (fun t => DualSupport.dual (g t)) by
    exact hh.restrict Subset.rfl (fun t ht => congrArg DualSupport.dual (hgu ht).symm)
  refine DualSupport.flow hg hj (uniqueDiffOn_Icc hT) ?_
  intro t ht y
  have hr : HasDerivWithinAt (fun r => g r y.val) (speed F k p f (data (u t) y.val))
      (Icc 0 T) t :=
    (S.eqn t ht y).2.congr (fun _ hr => congrFun (hgu hr) _) (congrFun (hgu ht) _)
  have hu := uniqueDiffOn_Icc hT t ht
  have hh := (Space.has_dt ((hg t ht y).differentiableAt (by simp))).hasDerivWithinAt
    (s:=Icc 0 T)
  have hv : Space.dt g t y.val = speed F k p f (data (u t) y.val) :=
    (hh.derivWithin hu).symm.trans (hr.derivWithin hu)
  dsimp only
  rw [hv,hgu ht]
  exact ⟨domain (strict S ht).dual_strict _,relation hn H E (strict S ht) (S.radial _ ht) y⟩

end PolarFlow

end Orlicz.Christoffel
