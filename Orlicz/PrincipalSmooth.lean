import Orlicz.PrincipalFrame
import Orlicz.LocalSupport
import ParabolicCurvature.Analysis.Rotated
import ParabolicCurvature.RootNewton
import ChristoffelMinkowski.MixedRadii

/-! # Smoothness of symmetric functions of the principal radii

An elementary symmetric function of the radii is a polynomial in the
entries of the radius tensor in an orthonormal frame. We apply this
identity before differentiating in space or time. The argument also
applies at a multiple principal radius.
-/

noncomputable section

open Set Filter Topology ConvexBody
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open ParabolicCurvature ParabolicCurvature.Analysis ParabolicCurvature.Evolution

namespace Orlicz.Path

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000

open Regularity Homotopy
variable {n : ℕ} {X : Path n}

/-- A smooth extension in the time and space variables restricts to
a smooth function along all curves in the principal frame. -/
theorem SmoothTime.smooth_of_extension (H : X.SmoothTime) (f : ℝ → Directions n → ℝ)
    (hs : ∀ t ∈ X.D, ∃ T : ℝ, t < T ∧ ∃ g : ℝ → Ambient n → ℝ,
      ∀ r ∈ Ico 0 T, ∀ u : Directions n,
        f r u = g r u.val ∧ ContDiffAt ℝ ∞ g.uncurry (r,u.val)) :
    X.frame.smooth (fun x => f x.1.val x.2) := by
  refine ⟨?_,?_,?_⟩
  · apply continuous_iff_continuousAt.mpr
    intro x
    obtain ⟨T,ht,g,hg⟩ := hs x.1.val x.1.prop
    let ψ := fun y : X.Points => (y.1.val,y.2.val)
    have hcψ : Continuous ψ :=
      (continuous_subtypeVal.comp continuous_fst).prodMk (continuous_subtypeVal.comp continuous_snd)
    have hc : ContinuousAt (g.uncurry ∘ ψ) x :=
      (hg x.1.val ⟨X.times x.1.prop,ht⟩ x.2).2.continuousAt.comp (f:=ψ) hcψ.continuousAt
    apply hc.congr_of_eventuallyEq
    filter_upwards [((continuous_subtypeVal.comp continuous_fst).tendsto x).eventually
      (gt_mem_nhds ht)] with y hy using (hg _ ⟨X.times y.1.prop,hy⟩ y.2).1
  · have hd (t : ℝ) (ht : t ∈ X.D) (u : Directions n) :
        DifferentiableWithinAt ℝ (fun z => f z u) X.D t := by
      obtain ⟨T,hT,g,hg⟩ := hs t ht
      obtain ⟨he,hc⟩ := hg t ⟨X.times ht,hT⟩ u
      apply (Space.has_dt (hc.differentiableAt (by simp))).differentiableAt.differentiableWithinAt.congr_of_eventuallyEq _ he
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hT)]
        with z hz hzT using (hg z ⟨X.times hz,hzT⟩ u).1
    intro x
    exact (X.frame_time (g:=f)
      (a:=fun y => derivWithin (fun z => f z y.2) X.D y.1.val)
      H (fun t ht u => (hd t ht u).hasDerivWithinAt) x).differentiableWithinAt
  intro x i
  obtain ⟨T,ht,g,hg⟩ := hs x.1.val x.1.prop
  let c := circle x.2 (X.axis x i) (X.axis_normal x i)
  have hc : ContDiff ℝ ∞ (fun t => (c t).val) :=
    (contDiff_id.cos.smul contDiff_const).add (contDiff_id.sin.smul contDiff_const)
  have hu := hg x.1.val ⟨X.times x.1.prop,ht⟩
  change ContDiff ℝ 2 (fun t => f x.1.val (c t))
  rw [show (fun t => f x.1.val (c t)) = g.uncurry ∘ fun t => (x.1.val,(c t).val) from
    funext fun _ => (hu _).1]
  exact contDiff_iff_contDiffAt.mpr fun t =>
    ((hu (c t)).2.comp t (contDiffAt_const.prodMk hc.contDiffAt)).of_le (by simp)

open Short in
attribute [local instance] derivativesGroup derivativesSpace bilinearGroup bilinearSpace
  dualGroup dualSpace derivativesFinite

theorem data_smooth {g : ℝ → Ambient n → ℝ} {t : ℝ} {x : Ambient n}
    (hg : ContDiffAt ℝ ∞ g.uncurry (t,x)) :
    ContDiffAt ℝ ∞ (fun p : ℝ × Ambient n => data (g p.1) p.2) (t,x) := by
  have hj : ContDiffAt ℝ ∞ (fun p : ℝ × Ambient n => Short.jet (g p.1) p.2) (t,x) :=
    hg.prodMk ((Space.smooth_dx hg).prodMk (Space.smooth_dx (Space.smooth_dx hg)))
  have hb : ContDiffAt ℝ ∞
      (fun p : ℝ × Ambient n => (((p.2,0,0),0) : Point n)) (t,x) :=
    (contDiffAt_snd.prodMk contDiffAt_const).prodMk contDiffAt_const
  simp_rw [Analysis.data_eq]
  exact hb.add (((lift_cd n).comp contDiff_snd).contDiffAt.clm_apply hj)

theorem homogeneous_support (M : Surface n) :
    Spherical.extend M.h = M.K.innerSupportFun := by
  funext w
  by_cases hw : w = 0
  · simp [hw,Spherical.extend,innerSupportFun_zero]
  rw [Spherical.extend,dite_eq_right hw]
  change ‖w‖ * M.K.innerSupportFun (‖w‖⁻¹ • w) = _
  rw [← innerSupportFun_smul_of_nonneg _ _ (norm_nonneg _),
    smul_inv_smul₀ (norm_ne_zero_iff.mpr hw)]

theorem radius_polynomial (M : Surface n) (x : Directions n) (k : ℕ) :
    radiusPolynomial k (data M.K.innerSupportFun x.val) = pk k (M.radii x) := by
  let z := data M.K.innerSupportFun x.val
  obtain ⟨_,e,he,hd⟩ := Scalar.initial_radii M x
  have hu : unitNormal z = z.1.1 := by rw [unitNormal,he.unit,inv_one,one_smul]
  apply radiusPolynomial_diagonal (z:=z) (e:=e) (hu.symm ▸ he)
  ext i j
  have hd' (a b : Fin n) : ⟪e a,z.1.2.2 (e b)⟫ = Newton.diag (M.radii x) a b :=
    congrFun (congrFun hd a) b
  by_cases hij : i = j
  · subst j
    simp [compression,hd',Newton.diag]
  simp [compression,hd',Newton.diag,hij,Ne.symm hij]


theorem SmoothTime.sPk (H : X.SmoothTime) (k : ℕ) :
    X.frame.smooth (fun x => pk k (X.r x)) := by
  apply H.smooth_of_extension (fun t x => pk k ((X.M t).radii x))
  intro t ht
  obtain ⟨T,htT,_,g,hg,hc⟩ := H t ht
  refine ⟨T,htT,fun r x => radiusPolynomial k (data (g r) x),?_⟩
  intro r hr x
  have he : g r = (X.M r).K.innerSupportFun :=
    (hg r hr).trans (homogeneous_support (X.M r))
  have hz : data (g r) x.val ∈ rootDomain n := he.symm ▸ (Scalar.initial (X.M r)).2 x
  refine ⟨?_,(radiusPolynomial_smooth k hz).comp (r,x.val) (data_smooth (hc r hr x))⟩
  change _ = radiusPolynomial k (data (g r) x.val)
  rw [he,radius_polynomial]

theorem SmoothTime.sσ (H : X.SmoothTime) (_hn : 0 < n) :
    X.frame.smooth X.det := by
  have he : X.det = fun x => pk n (X.r x) :=
    funext fun x => ((X.M x.1.val).density x.2).symm
  rw [he]
  exact H.sPk n

theorem SmoothTime.sκ (H : X.SmoothTime) {k : ℕ} (hk : k ≤ n) :
    X.frame.smooth (fun x => pk k (κ X.r x)) := by
  have hp (x : X.Points) : ∀ i, 0 < X.r x i := ((X.M x.1.val).principal x.2).1
  have he : (fun x => pk k (κ X.r x)) =
      fun x => pk (n-k) (X.r x) / pk n (X.r x) :=
    funext fun x => (eq_div_iff (pk_pos le_rfl (hp x)).ne').mpr (pk_inv_mul_top hk (hp x))
  rw [he]
  exact X.frame.div (H.sPk _) (H.sPk _) (fun x => pk_pos le_rfl (hp x))

theorem SmoothTime.sW (H : X.SmoothTime) (hn : 0 < n) :
    X.frame.smooth (Regularity.W X.r) := by
  have h₁ := H.sκ (show 1 ≤ n from hn)
  have h₂ : X.frame.smooth (fun x => pk 2 (κ X.r x)) := by
    by_cases h : 2 ≤ n
    · exact H.sκ h
    have he : (Finset.univ : Finset (Fin n)).powersetCard 2 = ∅ :=
      Finset.powersetCard_eq_empty.mpr (by simpa using lt_of_not_ge h)
    simpa [pk,he] using X.frame.const 0
  have he : Regularity.W X.r = fun x =>
      pk 1 (κ X.r x) * pk 1 (κ X.r x) - 2 * pk 2 (κ X.r x) := by
    funext x
    rw [NewtonInequality.twice_pk_two,← sq,sub_sub_cancel]
    rfl
  rw [he]
  exact X.frame.sub (X.frame.mul h₁ h₁) (X.frame.mul (X.frame.const 2) h₂)

end Orlicz.Path
