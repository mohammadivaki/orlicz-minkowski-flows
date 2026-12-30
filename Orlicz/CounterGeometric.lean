import Orlicz.Flows
import ChristoffelMinkowski.InitialHypersurface
import ChristoffelMinkowski.LabelFlowMotion

/-! # The scalar equation of an arbitrary geometric solution

We maximize the heights of the smooth extension of the embedding, as in
ChristoffelMinkowski.SupportRegularity. The nondegeneracy of this maximum
follows from positive principal radii and immersion. The extended maximum
also determines the right derivative of the support at the initial time.
-/

noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace Orlicz.Counter

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 650000

open LabelFlow Continuation

variable {n : ℕ} {X : Path n} {f : Profile n} {ϕ : ℝ → ℝ}
    {Z : ℝ → Ambient n → Ambient n} {t : ℝ}

namespace Geometric

def height (Z : ℝ → Ambient n → Ambient n) (r : ℝ) (u : Ambient n) :=
  sSup ((fun y : Directions n => ⟪Z r y.val,u⟫) '' univ)

theorem slice (W : X.GeometricFlow f ϕ) (ht : 0 ≤ t) : InitialHypersurface (W.x t) := by
  apply StrictInitial.initialHypersurface
  refine ⟨(W.embedded t ht).injective,W.immersed t ht,fun y =>
    ⟨_,(W.outward t ht).supporting y⟩,fun u => ?_⟩
  rw [W.support t ht]
  exact ⟨_,(X.M t).principal u⟩

theorem height_smooth {x : C(Directions n,Ambient n)}
    (h : InitialHypersurface x) (he : ∀ y : Directions n, Z t y.val = x y)
    (hs : ∀ y : Directions n, ContDiffAt ℝ ∞ Z.uncurry (t,y.val)) (u : Directions n) :
    ContDiffAt ℝ ∞ (height Z).uncurry (t,u.val) := by
  have : Nonempty (Directions n) := ⟨u⟩
  obtain ⟨y,hy⟩ := (Embedding.support_max x u).1
  have ho : Embedding.Contact x u y := fun z =>
    ((Embedding.support_max x u).2 (mem_range_self z)).trans_eq hy.symm
  let H := fun (p : ℝ × Ambient n) z => ⟪Z p.1 z,p.2⟫
  apply SmoothMaximum.smooth (f:=H) (y:=y)
  · intro z
    have hZ := (hs z).comp (f:=fun q : (ℝ × Ambient n) × Ambient n => (q.1.1,q.2))
      ((t,u.val),z.val) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
    exact hZ.inner ℝ contDiffAt_fst.snd
  · intro z hz
    simp only [H,he]
    exact h.strict_maximum ho z hz
  · intro c hc hm d hd a ha ha'
    refine h.nondegenerate ho c hc hm d hd a ?_ ha'
    simpa only [H,he,InitialHypersurface.radial_value] using ha

variable (W : X.GeometricFlow f ϕ)
    (hz : ∀ t, 0 ≤ t → ∀ y : Directions n,
       Z t y.val = W.x t y ∧ ContDiffAt ℝ ∞ Z.uncurry (t,y.val))

include hz

theorem height_eq (ht : 0 ≤ t) (u : Directions n) : height Z t u.val = X.h t u := by
  rw [← W.support t ht]
  simp only [height,fun y => (hz t ht y).1]
  rfl

theorem smooth (hd : X.D = Ici 0) : X.SmoothTime := by
  intro t _
  refine ⟨t+1,lt_add_one _,fun r hr => hd.symm ▸ (mem_Ici.mpr hr.1),
    fun r => rawExtend fun u : Directions n => height Z r u.val,fun r hr => ?_,fun r hr u => ?_⟩
  · rw [← rawExtend_eq_extend]
    exact congrArg rawExtend (funext (height_eq W hz hr.1))
  · exact rawExtend_smooth (f:=height Z) (u:=u)
      (height_smooth (slice W hr.1) (fun y => (hz r hr.1 y).1)
        (fun y => (hz r hr.1 y).2) u)

theorem equation (hd : X.D = Ici 0) (ht : t ∈ X.D) (u : Directions n) :
    HasDerivWithinAt (fun z => X.h z u) (X.v f ϕ t u) X.D t := by
  have : Nonempty (Directions n) := ⟨u⟩
  have ht' : 0 ≤ t := X.times ht
  have hs (y : Directions n) := (hz t ht' y).2
  have hh := height_smooth (Z:=Z) (slice W ht') (fun y => (hz t ht' y).1) hs u
  have dh := Space.has_dt (hh.differentiableAt (by simp))
  obtain ⟨y,hy⟩ := (Embedding.support_max (W.x t) u).1
  have ho : Embedding.Contact (W.x t) u y := fun z =>
    ((Embedding.support_max (W.x t) u).2 (mem_range_self z)).trans_eq hy.symm
  have hν := (W.outward t ht').unique u y ho
  have hc : ⟪W.x t y,u.val⟫ = X.h t u := by rw [← W.support t ht']; exact hy
  have hX : Space.dt Z t y.val = X.vectorSpeed f ϕ t (W.x t y) (W.ν t y) := by
    have hu : UniqueDiffWithinAt ℝ X.D t := hd.symm ▸ uniqueDiffOn_Ici _ _ ht'
    apply hu.eq_deriv _ _ (W.motion t ht' y).hasDerivWithinAt
    exact (Space.has_dt ((hs y).differentiableAt (by simp))).hasDerivWithinAt.congr
      (fun r hr => (hz r (X.times hr) y).1.symm) (hz t ht' y).1.symm
  have hm : IsLocalMax (fun r => ⟪Z r y.val,u.val⟫ - height Z r u.val) t := by
    filter_upwards [near_position hs] with r hr
    rw [(hz t ht' y).1,height_eq W hz ht',hc,sub_self]
    apply sub_nonpos.mpr
    rw [← hr y]
    have he : height Z r u.val = Embedding.support (restrictPosition (Z r)) u := by
      simp only [Embedding.support,ContinuousMap.coe_mk,hr]
      rfl
    rw [he]
    exact (Embedding.support_max _ _).2 (mem_range_self y)
  have he := hm.hasDerivAt_eq_zero
    (((Space.has_dt ((hs y).differentiableAt (by simp))).inner ℝ
      (hasDerivAt_const t u.val)).sub dh)
  have h : Space.dt (height Z) t u.val = X.v f ϕ t u := by
    rw [inner_zero_right,zero_add,sub_eq_zero,hX,hν,Path.vectorSpeed,inner_sub_left,
      real_inner_smul_left,real_inner_smul_left,real_inner_self_eq_norm_sq,norm_dir,one_pow,
      mul_one,hc,Surface.curvature_eq,div_inv_eq_mul] at he
    exact he.symm
  rw [← h]
  exact dh.hasDerivWithinAt.congr
    (fun r hr => (height_eq W hz (X.times hr) u).symm) (height_eq W hz ht' u).symm

end Geometric

/-- This implication applies also to a time-dependent dilation coefficient. -/
theorem geometric_scalar_general (hd : X.D = Ici 0) (W : X.GeometricFlow f ϕ) :
    X.SmoothTime ∧ ∀ t ∈ X.D, ∀ u, HasDerivWithinAt (fun z => X.h z u) (X.v f ϕ t u) X.D t := by
  obtain ⟨Z,hz⟩ := W.spacetime
  exact ⟨Geometric.smooth W hz hd,fun _ ht => Geometric.equation W hz hd ht⟩

theorem geometric_scalar {X : Path 2} {f : Profile 2} {ϕ : ℝ → ℝ}
    (hd : X.D = Ici 0) (hn : X.Local) (W : X.GeometricFlow f ϕ) :
    X.SmoothTime ∧ ∀ t ∈ X.D, ∀ u, HasDerivWithinAt (fun z => X.h z u) (X.v f ϕ t u) X.D t := by
  obtain ⟨hs,he⟩ := geometric_scalar_general hd W
  refine ⟨hs,fun t ht u => ?_⟩
  simpa only [Path.v,hn t ht] using he t ht u

end Orlicz.Counter
