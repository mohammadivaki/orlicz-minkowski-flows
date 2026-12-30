import Orlicz.EmbeddingSupport
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # The tangential equation for the moving normal

We adapt the argument of ChristoffelMinkowski.LabelFlowField from the
Christoffel–Minkowski flows formalization. Here the tangential component
to remove is that of ∂ₜG + ηG, where G is the inverse Gauss map.
-/

noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace Orlicz

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 650000

variable {n : ℕ} {X : Path n} {f : Profile n} {ϕ : ℝ → ℝ} {a t : ℝ}

open LabelFlow Space InnerProductSpace

namespace Lift.Extension

variable (E : Extension X f ϕ) (ht : 0 ≤ t) (u : Directions n)

include ht in
theorem smooth_gauss : ContDiffAt ℝ ∞ (G E.s).uncurry (t,u.val) := by
  let J := (toDual ℝ (Ambient n)).symm.toContinuousLinearEquiv
  have hd := smooth_dx (E.smooth t ht u)
  exact ((E.smooth t ht u).smul contDiffAt_snd).add
    ((J.contDiff.contDiffAt.comp _ hd).sub ((hd.clm_apply contDiffAt_snd).smul contDiffAt_snd))

include ht in
theorem dt_inner : ⟪u.val,dt (G E.s) t u.val⟫ = dt E.s t u.val := by
  have hd := (has_dt ((E.smooth_gauss ht u).differentiableAt (by simp))).inner ℝ
    (hasDerivAt_const _ u.val)
  simp only [gauss_inner,inner_zero_right,zero_add] at hd
  rw [real_inner_comm]
  exact hd.unique (has_dt ((E.smooth t ht u).differentiableAt (by simp)))

include ht in
theorem smooth_L : ContDiffAt ℝ ∞ (L E.s).uncurry (t,u.val) := by
  have hr := (smooth_radial n).contDiffAt.comp (f:=Prod.snd) (t,u.val) contDiffAt_snd
  exact ((smooth_dx (E.smooth_gauss ht u)).clm_comp (contDiffAt_const.sub hr)).add hr

include ht in
theorem gauss_model : G E.s t = (model (X.M t)).gauss :=
  gauss_eq (E.support t ht).symm

include ht in
theorem inner_L (w : Ambient n) : ⟪u.val,L E.s t u.val w⟫ = ⟪u.val,w⟫ := by
  let v : Tangent u := ⟨Newton.project u.val w,
    Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      (Newton.project_normal (norm_dir u) _)⟩
  have hv := Submodule.mem_orthogonal_singleton_iff_inner_right.mp
    ((model (X.M t)).derivative_tangent u v)
  rw [L_apply,dx,E.gauss_model ht,inner_add_right,hv,real_inner_smul_right,
    real_inner_self_eq_norm_sq,norm_dir,one_pow,mul_one,zero_add]

include ht in
theorem invertible : (L E.s t u.val).IsInvertible := by
  have hker (w : Ambient n) (hw : L E.s t u.val w = 0) : w = 0 := by
    have hn : ⟪u.val,w⟫ = 0 := by rw [← E.inner_L ht u w,hw,inner_zero_right]
    rw [L_apply,Newton.project,hn,zero_smul,sub_zero,add_zero,dx,E.gauss_model ht] at hw
    let v : Tangent u := ⟨w,Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hn⟩
    have hv : (model (X.M t)).dGauss u v = 0 := Subtype.ext hw
    exact congrArg Subtype.val (((model (X.M t)).dGauss_bijective (strict _) u).1
      (hv.trans (map_zero _).symm))
  let A := (L E.s t u.val).toLinearMap
  have hi : Function.Injective A := LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr hker)
  exact ⟨(LinearEquiv.ofBijective A ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩
    ).toContinuousLinearEquiv,rfl⟩

def target (t : ℝ) (x : Ambient n) := dt (G E.s) t x + E.η t • G E.s t x

def drift (t : ℝ) (x : Ambient n) : Ambient n :=
  let v := (L E.s t x).inverse (E.target t x)
  ⟪x,v⟫ • x - ⟪x,x⟫ • v

theorem drift_tangent (r : ℝ) (x : Ambient n) : ⟪x,E.drift r x⟫ = 0 := by
  simp only [drift,inner_sub_right,real_inner_smul_right,mul_comm,sub_self]

include ht in
theorem drift_smooth : ContDiffAt ℝ ∞ E.drift.uncurry (t,u.val) := by
  have hg := E.smooth_gauss ht u
  have hη := (E.smooth_factor t ht).comp (f:=Prod.fst) (t,u.val) contDiffAt_fst
  have hw : ContDiffAt ℝ ∞ E.target.uncurry (t,u.val) :=
    (smooth_dt hg).add (hη.smul hg)
  have hv := ((E.invertible ht u).contDiffAt_map_inverse.comp (t,u.val)
    (E.smooth_L ht u)).clm_apply hw
  exact ((contDiffAt_snd.inner ℝ hv).smul contDiffAt_snd).sub
    ((contDiffAt_snd.inner ℝ contDiffAt_snd).smul hv)

def coefficient (X : Path n) (f : Profile n) (ϕ : ℝ → ℝ) (t : ℝ) (u : Directions n) :=
  f u * X.h t u * ϕ (X.h t u) * (X.M t).σ u

include ht in
theorem target_inner : ⟪u.val,E.target t u.val⟫ = coefficient X f ϕ t u := by
  rw [target,inner_add_right,real_inner_smul_right,real_inner_comm (G _ _ _) u.val,
    gauss_inner,E.dt_inner ht u,E.equation t ht,E.support t ht,E.factor t ht]
  exact sub_add_cancel _ _

include ht in
theorem cancel :
    dt (G E.s) t u.val + dx (G E.s) t u.val (E.drift t u.val) =
      coefficient X f ϕ t u • u.val - X.η t • G E.s t u.val := by
  let v := (L E.s t u.val).inverse (E.target t u.val)
  have he : L E.s t u.val v = E.target t u.val :=
    (E.invertible ht u).self_apply_inverse _
  have hn : ⟪u.val,v⟫ = coefficient X f ϕ t u := by
    rw [← E.inner_L ht u v,he,E.target_inner ht u]
  have hf : E.drift t u.val = - Newton.project u.val v := by
    change ⟪u.val,v⟫ • u.val - ⟪u.val,u.val⟫ • v = _
    rw [real_inner_self_eq_norm_sq,norm_dir,one_pow,one_smul,Newton.project,neg_sub]
  rw [eq_sub_iff_add_eq,add_right_comm,← E.factor t ht]
  change E.target t u.val + _ = _
  rw [← he,L_apply,hf,map_neg,hn,add_right_comm,add_neg_cancel,zero_add]

include ht in
theorem along {γ : ℝ → Ambient n} (he : γ t = u.val) (hd : HasDerivAt γ (E.drift t u.val) t) :
    HasDerivAt (fun r => G E.s r (γ r))
      (coefficient X f ϕ t u • u.val - X.η t • G E.s t u.val) t := by
  have hg := (E.smooth_gauss ht u).differentiableAt (by simp)
  have hf : HasFDerivAt (G E.s).uncurry (fderiv ℝ (G E.s).uncurry (t,u.val)) (t,γ t) := by
    rw [he]
    exact hg.hasFDerivAt
  have hγ := hf.comp_hasDerivAt (f:=fun r => (r,γ r)) t (HasDerivAt.prodMk (hasDerivAt_id' t) hd)
  apply hγ.congr_deriv
  rw [← E.cancel ht u,has_dx hg,dt,← map_add]
  simp

end Lift.Extension

end Orlicz
