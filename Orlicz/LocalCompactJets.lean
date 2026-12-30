import Orlicz.LocalCompactAngular
import Orlicz.LocalMaximal
import ParabolicCurvature.ParabolicConvergence

/-! # Derivative estimates for the reciprocal polar body

The Gauss parametrization and its angular part have uniform derivative
bounds by composition. The differential of the angular map remains in
a compact subset of the invertible maps. Differentiating the inverse
relation yields uniform bounds for every derivative of the
angular parametrization of the reciprocal polar body.
-/

noncomputable section

open Set Filter Topology Metric
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open ParabolicCurvature ParabolicCurvature.Analysis ParabolicCurvature.Evolution

namespace Orlicz.Scalar

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000

open Christoffel.PolarFlow
open Polar DualSupport
open Short (projection Endomorphism)

open Continuation (JetBound tube tube_open tube_sphere tube_ne tube_fixed unit unit_mem
  unit_smooth directionOf directionOf_val inverse_coordinates)

variable {n : ℕ} {ι : Type*} {s : ι → Ambient n → ℝ} {K : Set (Point n)}

private theorem gauss_jets
    (hj : ∀ m, JetBound (sphere (0 : Ambient n) 1) s m) (m : ℕ) :
    JetBound (sphere (0 : Ambient n) 1) (fun i => LabelFlow.inverseGauss (s i)) m := by
  let Q := fun p : Ambient n × ℝ × (Ambient n →L[ℝ] ℝ) =>
    p.2.1 • p.1 + ((InnerProductSpace.toDual ℝ (Ambient n)).symm p.2.2 - p.2.2 p.1 • p.1)
  have hQ : ContDiff ℝ ∞ Q := by
    let L := (InnerProductSpace.toDual ℝ (Ambient n)).symm.toContinuousLinearEquiv
    exact (contDiff_snd.fst.smul contDiff_fst).add
      ((L.contDiff.comp contDiff_snd.snd).sub
        ((contDiff_snd.snd.clm_apply contDiff_fst).smul contDiff_fst))
  have hi : JetBound (sphere (0 : Ambient n) 1) (fun _ : ι => id) m :=
    JetBound.fixed (isCompact_sphere _ _) Subset.rfl (fun _ _ => contDiffAt_id)
  exact (hi.pair ((hj m).pair (hj (m+1)).derivative)).smooth_comp hQ

private theorem angular_jets
    (hj : ∀ m, JetBound (sphere (0 : Ambient n) 1) s m)
    {A : Set (Ambient n)} (hA : IsCompact A) (hne : ∀ w ∈ A, w ≠ 0)
    (hmap : ∀ i, MapsTo (LabelFlow.inverseGauss (s i)) (sphere (0 : Ambient n) 1) A)
    (m : ℕ) : JetBound (sphere (0 : Ambient n) 1) (fun i => DualSupport.angular (s i)) m := by
  have hg := (gauss_jets hj m).compact_comp (w:=unit) hA hmap
    (fun w hw => unit_smooth (hne w hw))
  have hu : JetBound (sphere (0 : Ambient n) 1) (fun _ : ι => unit) m :=
    JetBound.fixed (isCompact_sphere _ _) Subset.rfl
      (fun _ hw => unit_smooth (tube_ne (tube_sphere n hw)))
  have hb := hg.comp hu (fun _ _ hw => unit_mem (tube_ne (tube_sphere n hw)))
  have hn : JetBound (sphere (0 : Ambient n) 1) (fun _ : ι => fun w => ‖w‖) m :=
    JetBound.fixed (isCompact_sphere _ _) Subset.rfl
      (fun _ hw => contDiffAt_norm ℝ (tube_ne (tube_sphere n hw)))
  have hc : ContDiff ℝ ∞ (fun w : ℝ × Ambient n => w.1 • w.2) :=
    contDiff_fst.smul contDiff_snd
  exact (hn.pair hb).smooth_comp hc

/-- Uniform two-sided polar duality for a bounded family of smooth
strictly convex supports. The input bounds are only needed on the sphere. -/
theorem dual_jets (hk : IsCompact K) (hi : K ⊆ rootDomain n)
    (hm : ∀ i, ∀ y : Directions n, data (s i) y.val ∈ K)
    (hs : ∀ i, Strict (s i))
    (hj : ∀ m, JetBound (sphere (0 : Ambient n) 1) s m) (m : ℕ) :
    JetBound (tube n) (fun i => dual (s i)) m := by
  have hA := hk.image_of_continuousOn (show ContinuousOn (position (n:=n)) K from
    fun _ hz => (root_position_smooth (hi hz)).continuousAt.continuousWithinAt)
  have hne : ∀ w ∈ position '' K, w ≠ 0 := by
    rintro _ ⟨z,hz,rfl⟩
    exact position_ne_zero (hi hz).1 (hi hz).2.1
  have hmap (i : ι) :
      MapsTo (LabelFlow.inverseGauss (s i)) (sphere (0 : Ambient n) 1) (position '' K) :=
    fun w hw => ⟨_,hm i ⟨w,hw⟩,point (s i) ⟨w,hw⟩⟩
  let q := fun i w => DualSupport.angular (dual (s i)) (unit w)
  have hq (i : ι) (w : Ambient n) (hw : w ∈ tube n) :
      q i w = (ray (dual (s i)) (directionOf w)).val := by
    unfold q
    rw [← directionOf_val hw,angular_apply (hs i).dual_strict]
  have hmq (i : ι) : MapsTo (q i) (tube n) (sphere (0 : Ambient n) 1) := by
    intro w hw
    rw [hq i w hw]
    exact Subtype.prop _
  have hb : JetBound (tube n) q m := by
    apply inverse_coordinates (tube_open n) (angular_jets hj hA hne hmap)
      (tube_fixed (w:=unit) (fun _ hn => unit_smooth hn)) _ hmq
      ⟨1,fun y hy => (unit_norm (⟨y,hy⟩ : Directions n)).le⟩ _
      (hk.image_of_continuousOn (show ContinuousOn differential K from
        fun _ hz => (differential_continuous (hi hz)).continuousWithinAt))
    · rintro _ ⟨z,hz,rfl⟩
      exact differential_invertible (hi hz)
    · intro i w hw
      exact ⟨_,hm i ⟨_,hmq i hw⟩,(differential_eq (hs i) ⟨_,hmq i hw⟩).symm⟩
    · intro i w hw
      exact (angular_smooth (hs i).dual_strict ⟨_,unit_mem (tube_ne hw)⟩).comp
        (f:=unit) w (unit_smooth (tube_ne hw))
    · intro i w hw
      rw [Function.comp_apply,hq i w hw,angular_apply (hs i),(hs i).reverse',directionOf_val hw]
  have ha := (gauss_jets hj m).compact_comp (w:=fun w => ‖w‖⁻¹) hA hmap
    (fun _ hw => (contDiffAt_norm ℝ (hne _ hw)).inv (norm_ne_zero_iff.mpr (hne _ hw)))
  apply (ha.comp hb hmq).congr (tube_open n)
  intro i w hw
  change dual (s i) w = ‖LabelFlow.inverseGauss (s i) (q i w)‖⁻¹
  rw [DualSupport.radial,hq i w hw,← (hs i).value,(hs i).reverse']


open ConvexBody
variable {P P' : Point n → ℝ} {M : Surface n} {X : Path n}

/-- Bounds on the derivatives of the homogeneous supports of the original path. -/
theorem Maximal.support_jets (H : Maximal P M X) (v : ℝ → Ambient n → ℝ)
    (h₀ : dual (v 0) = Analysis.normalize M.K.innerSupportFun)
    (G : Global P (rootDomain n) (fun t => dual (v t))) (G' : Global P' (rootDomain n) v)
    (B : Analysis.Bounds (rootDomain n) (Ici 0) v) :
    X.D = Ici 0 ∧ ∀ m, JetBound (tube n)
      (fun t : Ici (0:ℝ) => (X.M t.val).K.innerSupportFun) m := by
  have ht (t : Ici (0:ℝ)) : 0 < t.val + 1 := add_pos_of_nonneg_of_pos t.prop zero_lt_one
  have hslab (t : Ici (0:ℝ)) : Slab P M (t.val+1) (fun r => dual (v r)) :=
    ⟨ht t,h₀,G _ (ht t)⟩
  refine ⟨Subset.antisymm X.times ?_,fun m => ?_⟩
  · rw [H.interval]
    exact fun t ht => ⟨_,_,hslab ⟨t,ht⟩,ht,lt_add_one _⟩
  let s := fun t : Ici (0:ℝ) => v t.val
  have hs (t : Ici (0:ℝ)) : Strict (s t) := by
    have hu := G' _ (ht t)
    have h : t.val ∈ Icc 0 (t.val + 1) := ⟨t.prop,(lt_add_one _).le⟩
    exact ⟨hu.smooth h,fun x => (hu.eqn t.val h x).1.2⟩
  have hj (k : ℕ) : JetBound (sphere (0 : Ambient n) 1) s k :=
    ⟨fun i x hx => (hs i).smooth ⟨x,hx⟩,fun j _ =>
      ⟨B.C j,fun i x hx => B.derivatives j i.val i.prop x (B.contains hx)⟩⟩
  have hh := dual_jets (s:=s) B.compact B.inside (fun i => B.data_mem i.val i.prop) hs hj m
  have hn : JetBound (tube n) (fun _ : Ici (0:ℝ) => fun w => ‖w‖) m :=
    tube_fixed (fun _ hw => contDiffAt_norm ℝ hw) m
  have hc : ContDiff ℝ ∞ (fun w : ℝ × ℝ => w.1 * w.2) := contDiff_fst.mul contDiff_snd
  apply ((hn.pair hh).smooth_comp hc).congr (tube_open n)
  intro t w _
  change (X.M t.val).K.innerSupportFun w = ‖w‖ * dual (v t.val) w
  have he : (X.M t.val).K.innerSupportFun (directionOf w).val =
      dual (v t.val) (directionOf w).val :=
    H.agreement (hslab t) t.val ⟨t.prop,lt_add_one _⟩ _
  rw [DualSupport.radial,← he,← innerSupportFun_smul_of_nonneg _ _ (norm_nonneg _),
    norm_smul_directionOf]

end Orlicz.Scalar
