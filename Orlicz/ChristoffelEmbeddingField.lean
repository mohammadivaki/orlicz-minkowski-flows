import Orlicz.ChristoffelEmbeddingSupport
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # The change of labels for (5.1)

We use the tangential equation from EmbeddingField, adapted from
ChristoffelMinkowski.LabelFlowField. In (5.1) the dilation coefficient
is one, and the normal velocity depends on all the principal radii.
-/

noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open ParabolicCurvature ParabolicCurvature.Analysis ParabolicCurvature.Evolution

namespace Orlicz.Christoffel

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 850000

variable {n k : ℕ} {a b p t T : ℝ} {F : (Fin n → ℝ) → ℝ}
    {f : Ambient n → ℝ} {P : Point n → ℝ} {u : ℝ → Ambient n → ℝ}

open LabelFlow Space InnerProductSpace

namespace Motion.Family

variable (E : Family P u) (ht : 0 ≤ t) (y : Directions n)

include ht in
theorem smooth_gauss : ContDiffAt ℝ ∞ (G E.s).uncurry (t,y.val) := by
  let J := (toDual ℝ (Ambient n)).symm.toContinuousLinearEquiv
  have hd := smooth_dx (E.smooth t ht y)
  exact ((E.smooth t ht y).smul contDiffAt_snd).add
    ((J.contDiff.contDiffAt.comp _ hd).sub ((hd.clm_apply contDiffAt_snd).smul contDiffAt_snd))

include ht in
theorem dt_inner : ⟪y.val,dt (G E.s) t y.val⟫ = dt E.s t y.val := by
  have hd := (has_dt ((E.smooth_gauss ht y).differentiableAt (by simp))).inner ℝ
    (hasDerivAt_const _ y.val)
  simp only [gauss_inner,inner_zero_right,zero_add] at hd
  rw [real_inner_comm]
  exact hd.unique (has_dt ((E.smooth t ht y).differentiableAt (by simp)))

include ht in
theorem smooth_L : ContDiffAt ℝ ∞ (L E.s).uncurry (t,y.val) := by
  have hr := (smooth_radial n).contDiffAt.comp (f:=Prod.snd) (t,y.val) contDiffAt_snd
  exact ((smooth_dx (E.smooth_gauss ht y)).clm_comp (contDiffAt_const.sub hr)).add hr

include ht in
theorem gauss_model : G E.s t = (E.B t).gauss :=
  gauss_eq (E.support t ht)

include ht in
theorem inner_L (w : Ambient n) : ⟪y.val,L E.s t y.val w⟫ = ⟪y.val,w⟫ := by
  let v : Tangent y := ⟨Newton.project y.val w,
    Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      (Newton.project_normal (unit_norm y) _)⟩
  have hv := Submodule.mem_orthogonal_singleton_iff_inner_right.mp
    ((E.B t).derivative_tangent y v)
  rw [L_apply,dx,E.gauss_model ht,inner_add_right,hv,real_inner_smul_right,
    real_inner_self_eq_norm_sq,unit_norm,one_pow,mul_one,zero_add]

include ht in
theorem invertible : (L E.s t y.val).IsInvertible := by
  have hker (w : Ambient n) (hw : L E.s t y.val w = 0) : w = 0 := by
    have hn : ⟪y.val,w⟫ = 0 := by rw [← E.inner_L ht y w,hw,inner_zero_right]
    rw [L_apply,Newton.project,hn,zero_smul,sub_zero,add_zero,dx,E.gauss_model ht] at hw
    let v : Tangent y := ⟨w,Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hn⟩
    have hv : (E.B t).dGauss y v = 0 := Subtype.ext hw
    exact congrArg Subtype.val (((E.B t).dGauss_bijective (E.strict t ht) y).1
      (hv.trans (map_zero _).symm))
  let A := (L E.s t y.val).toLinearMap
  have hi : Function.Injective A := LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr hker)
  exact ⟨(LinearEquiv.ofBijective A ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩
    ).toContinuousLinearEquiv,rfl⟩

def target (t : ℝ) (x : Ambient n) := dt (G E.s) t x + G E.s t x

def drift (t : ℝ) (x : Ambient n) : Ambient n :=
  let v := (L E.s t x).inverse (E.target t x)
  ⟪x,v⟫ • x - ⟪x,x⟫ • v

theorem drift_tangent (r : ℝ) (x : Ambient n) : ⟪x,E.drift r x⟫ = 0 := by
  simp only [drift,inner_sub_right,real_inner_smul_right,mul_comm,sub_self]

include ht in
theorem drift_smooth : ContDiffAt ℝ ∞ E.drift.uncurry (t,y.val) := by
  have hg := E.smooth_gauss ht y
  have hw : ContDiffAt ℝ ∞ E.target.uncurry (t,y.val) :=
    (smooth_dt hg).add hg
  have hv := ((E.invertible ht y).contDiffAt_map_inverse.comp (t,y.val)
    (E.smooth_L ht y)).clm_apply hw
  exact ((contDiffAt_snd.inner ℝ hv).smul contDiffAt_snd).sub
    ((contDiffAt_snd.inner ℝ contDiffAt_snd).smul hv)

def normal (t : ℝ) (y : Directions n) := P (data (E.s t) y.val) + E.s t y.val

include ht in
theorem target_inner : ⟪y.val,E.target t y.val⟫ = E.normal t y := by
  rw [target,inner_add_right,real_inner_comm (G _ _ _) y.val,
    gauss_inner,E.dt_inner ht y,E.equation t ht]
  rfl

include ht in
theorem cancel :
    dt (G E.s) t y.val + dx (G E.s) t y.val (E.drift t y.val) =
      E.normal t y • y.val - G E.s t y.val := by
  let v := (L E.s t y.val).inverse (E.target t y.val)
  have he : L E.s t y.val v = E.target t y.val :=
    (E.invertible ht y).self_apply_inverse _
  have hn : ⟪y.val,v⟫ = E.normal t y := by
    rw [← E.inner_L ht y v,he,E.target_inner ht y]
  have hf : E.drift t y.val = - Newton.project y.val v := by
    change ⟪y.val,v⟫ • y.val - ⟪y.val,y.val⟫ • v = _
    rw [real_inner_self_eq_norm_sq,unit_norm,one_pow,one_smul,Newton.project,neg_sub]
  rw [eq_sub_iff_add_eq,add_right_comm]
  change E.target t y.val + _ = _
  rw [← he,L_apply,hf,map_neg,hn,add_right_comm,add_neg_cancel,zero_add]

include ht in
theorem along {γ : ℝ → Ambient n} (he : γ t = y.val) (hd : HasDerivAt γ (E.drift t y.val) t) :
    HasDerivAt (fun r => G E.s r (γ r))
      (E.normal t y • y.val - G E.s t y.val) t := by
  have hg := (E.smooth_gauss ht y).differentiableAt (by simp)
  have hf : HasFDerivAt (G E.s).uncurry (fderiv ℝ (G E.s).uncurry (t,y.val)) (t,γ t) := by
    rw [he]
    exact hg.hasFDerivAt
  have hγ := hf.comp_hasDerivAt (f:=fun r => (r,γ r)) t (HasDerivAt.prodMk (hasDerivAt_id' t) hd)
  apply hγ.congr_deriv
  rw [← E.cancel ht y,has_dx hg,dt,← map_add]
  simp

include ht in
theorem normal_eq (H : Speed k p f F P) :
    E.normal t y = normalSpeed k p f F (G E.s t y.val) y
      (fun i => ((E.B t).radii y i)⁻¹) := by
  have hr : Radii (data (E.s t) y.val) ((E.B t).radii y) := by
    rw [← E.support t ht]
    exact data_radii _ (E.strict t ht) y
  rw [normal,H.value _ (E.domain t ht y) _ hr (unit_norm y),normalSpeed,gauss_inner]
  change f y.val * E.s t y.val ^ (2-p) * F ((E.B t).radii y) ^ k -
    E.s t y.val + E.s t y.val = _
  simp only [inverseCurvature,inv_inv,inv_pow,div_inv_eq_mul,sub_add_cancel]

end Motion.Family

end Orlicz.Christoffel
