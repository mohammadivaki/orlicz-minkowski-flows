import Orlicz.PrincipalFrame
import Orlicz.Initial
noncomputable section
open Set Filter Topology MeasureTheory ConvexBody
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
namespace Orlicz
variable {n : ℕ}
variable {ϕ Φ : ℝ → ℝ} {μ : Measure (Directions n)} {f : Profile n}

open Homotopy Regularity
namespace Path

variable (X : Path n)

theorem angular_smooth {g : Directions n → ℝ} (h : Paper.Smooth g) (x : X.Points) (i : Fin n) :
    ContDiff ℝ 2 (fun t => g (X.geodesic x i t).2) := by
  let c := circle x.2 (X.axis x i) (X.axis_normal x i)
  have hc : ContDiff ℝ ∞ (fun t => (c t).val) :=
    (contDiff_id.cos.smul contDiff_const).add (contDiff_id.sin.smul contDiff_const)
  have h' : ContDiff ℝ ∞ (fun t => g (c t)) := by
    rw [show (fun t => g (c t)) = Paper.radial g ∘ fun t => (c t).val from
      funext fun _ => (Paper.radial_val g _).symm]
    exact contDiff_iff_contDiffAt.mpr fun t =>
      (Paper.smooth_iff.mp h (c t)).comp t hc.contDiffAt
  exact h'.of_le (by simp)

theorem frame_datum (hf : Paper.Smooth f) :
    X.frame.smooth (fun x => f x.2) := by
  refine ⟨f.continuous.comp continuous_snd,fun x => ?_,X.angular_smooth hf⟩
  change DifferentiableWithinAt ℝ (fun _ : ℝ => f x.2) (X.frame.side x) 0
  exact differentiableWithinAt_const _

variable {X}
theorem frame_equation (hs : X.SmoothTime)
    (he : ∀ t ∈ X.D, ∀ u, HasDerivWithinAt (fun z => X.h z u) (X.v f ϕ t u) X.D t)
    (x : X.Points) :
    HasDerivWithinAt (fun s => X.height (X.frame.τ x s)) (X.v f ϕ x.1.val x.2)
      (X.frame.side x) 0 :=
  X.frame_time (g := fun z u => X.h z u) (a := fun y => X.v f ϕ y.1.val y.2)
    hs (fun t ht u => he t ht u) x

theorem frame_height (hs : X.SmoothTime)
    (he : ∀ t ∈ X.D, ∀ u, HasDerivWithinAt (fun z => X.h z u) (X.v f ϕ t u) X.D t) :
    X.frame.smooth X.height := by
  refine ⟨hs.height_cont,fun x => (frame_equation hs he x).differentiableWithinAt,?_⟩
  intro x i
  have hh : Paper.Smooth (X.h x.1.val) := by
    intro u
    have hu : u.val ≠ 0 := norm_ne_zero_iff.mp ((norm_dir u).trans_ne one_ne_zero)
    exact ⟨_,(X.M x.1.val).smooth.contDiffAt (isOpen_compl_singleton.mem_nhds hu),
      Eventually.of_forall fun _ => rfl⟩
  exact X.angular_smooth hh x i

theorem frame_motion (hs : X.SmoothTime)
    (he : ∀ t ∈ X.D, ∀ u, HasDerivWithinAt (fun z => X.h z u) (X.v f ϕ t u) X.D t) :
    X.frame.dt X.height = fun x =>
      Regularity.V X.height X.det (fun y => f y.2) ϕ x - X.rate x * X.height x := by
  funext x
  have hu : UniqueDiffWithinAt ℝ (X.frame.side x) 0 := by
    unfold Regularity.Frame.side
    split
    · exact uniqueDiffWithinAt_Ici _
    exact uniqueDiffWithinAt_Iic _
  exact (frame_equation hs he x).derivWithin hu

end Path
end Orlicz
