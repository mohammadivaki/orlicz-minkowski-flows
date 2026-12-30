import Orlicz.LocalPolarSpeed
import Orlicz.ChristoffelDualFlow

/-! # Equivalence of the polar and primal support equations -/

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


theorem dual_normalize (s : Ambient n → ℝ) :
    Analysis.normalize (DualSupport.dual s) = DualSupport.dual s :=
  funext fun v => (DualSupport.radial s v).symm

theorem dual_dual (hs : Strict s) :
    DualSupport.dual (DualSupport.dual s) = Analysis.normalize s := by
  funext v
  let w := directionOf v
  rw [DualSupport.radial]
  have he := hs.dual_strict.value (ray s w)
  rw [hs.reverse,hs.position,norm_smul,unit_norm,mul_one,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (hs.pos w)),inv_inv] at he
  exact he

private theorem scale_identity {s h P Q R c : ℝ} (hs : 0 < s)
    (hP : P + h = c * (Q + h)) (hQ : Q = -(h/s) * R) :
    P = -(h/s) * (s + c * (R-s)) := by
  rw [hQ] at hP
  field_simp at hP ⊢
  linarith only [hP]

theorem speed_relation (hn : 0 < n) (hf : Paper.Smooth f) (hp : ∀ u, 0 < f u)
    (E : Operator f ϕ P) (hs : Strict s)
    (hR : ∀ v, s v = s (directionOf v).val) (y : Directions n) :
    P (data (DualSupport.dual s) (ray s y).val) =
      -(DualSupport.dual s (ray s y).val / s y.val) * polarSpeed f ϕ (data s y.val) := by
  let w := ray s y
  obtain ⟨B,hB,hb⟩ := hs.dual_strict.model
  have hr : Radii (data (DualSupport.dual s) w.val) (B.radii w) :=
    hB ▸ data_radii B hb w
  have H := geometricMean_structure hn
  obtain ⟨Q,hQ⟩ := Christoffel.speed_exists hn hn 1 (radial_smooth hf hp) H
  have ht := relation hn H hQ hs hR y
  have hz := domain hs.dual_strict w
  have hh : h (data s y.val) = DualSupport.dual s w.val := by rw [h,point,hs.value]
  rw [polarSpeed,hh]
  refine scale_identity (hs.pos y) ?_ ht
  rw [E.value _ hz _ hr (unit_norm w),hQ.value _ hz _ hr (unit_norm w),
    geometricMean_power hn hr.1,show (2:ℝ)-1=1 by norm_num,Real.rpow_one]
  change Paper.radial f w.val * DualSupport.dual s w.val * ϕ (DualSupport.dual s w.val) *
    pk n (B.radii w) - DualSupport.dual s w.val + DualSupport.dual s w.val =
    ϕ (DualSupport.dual s w.val) *
      (Paper.radial f w.val * DualSupport.dual s w.val * pk n (B.radii w) -
        DualSupport.dual s w.val + DualSupport.dual s w.val)
  ring

theorem primal_flow (hn : 0 < n) (hf : Paper.Smooth f) (hp : ∀ u, 0 < f u)
    (A : Orlicz.Speed ϕ) (E : Operator f ϕ P) (hT : 0 < T)
    (S : Analysis.Flow (polarSpeed f ϕ) (rootDomain n) (Icc 0 T) u) :
    Analysis.Flow P (rootDomain n) (Icc 0 T) (fun t => DualSupport.dual (u t)) := by
  obtain ⟨g,hg,hgu⟩ := S.extension hT (rootDomain_open n) (polarSmooth hn hf hp A)
  have hj : ∀ t ∈ Icc 0 T, Strict (g t) := by
    intro t ht
    rw [hgu ht]
    exact strict S ht
  suffices hh : Analysis.Flow P (rootDomain n) (Icc 0 T) (fun t => DualSupport.dual (g t)) by
    exact hh.restrict Subset.rfl (fun t ht => congrArg DualSupport.dual (hgu ht).symm)
  refine DualSupport.flow hg hj (uniqueDiffOn_Icc hT) ?_
  intro t ht y
  have hr : HasDerivWithinAt (fun r => g r y.val) (polarSpeed f ϕ (data (u t) y.val))
      (Icc 0 T) t :=
    (S.eqn t ht y).2.congr (fun _ hr => congrFun (hgu hr) _) (congrFun (hgu ht) _)
  have hu := uniqueDiffOn_Icc hT t ht
  have hh := (Space.has_dt ((hg t ht y).differentiableAt (by simp))).hasDerivWithinAt
    (s:=Icc 0 T)
  have hv : Space.dt g t y.val = polarSpeed f ϕ (data (u t) y.val) :=
    (hh.derivWithin hu).symm.trans (hr.derivWithin hu)
  dsimp only
  rw [hv,hgu ht]
  exact ⟨domain (strict S ht).dual_strict _,speed_relation hn hf hp E (strict S ht)
    (S.radial _ ht) y⟩

end Orlicz.Scalar
