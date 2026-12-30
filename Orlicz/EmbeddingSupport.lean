import Orlicz.PrincipalSmooth
import ChristoffelMinkowski.LabelFlowField

/-! # Smooth extensions of the support and of the normalization factor

The support equation at one fixed normal determines the time-dependent
coefficient. The determinant is a polynomial in the radius tensor
and remains smooth at multiple principal radii.
-/

noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace Orlicz

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 650000

variable {n : ℕ} {X : Path n} {f : Profile n} {ϕ : ℝ → ℝ} {a t : ℝ}

open ParabolicCurvature ParabolicCurvature.Analysis ParabolicCurvature.Evolution

namespace Lift

def model (M : Surface n) : WeakLimit.Support (Ambient n) n where
  s := M.K.innerSupportFun
  smooth u := M.smooth.contDiffAt (isOpen_compl_singleton.mem_nhds
    (norm_ne_zero_iff.mp ((norm_dir u).trans_ne one_ne_zero)))
  positive := M.pos
  radii := fun u => M.radii u ∘ Tuple.sort (M.radii u)
  ordered _ := Tuple.monotone_sort _
  principal u := ((M.principal u).reorder (Tuple.sort _)).2

theorem strict (M : Surface n) : (model M).Strict :=
  fun u _ => (M.principal u).1 _

theorem body_eq (M : Surface n) : Introduction.supportBody (model M) = M.K := by
  apply ConvexBody.eq_iff_forall_innerSupportFun_sphere_eq.mpr
  exact Introduction.supportBody_sphere _ (strict M)

structure Extension (X : Path n) (f : Profile n) (ϕ : ℝ → ℝ) where
  s : ℝ → Ambient n → ℝ
  η : ℝ → ℝ
  support : ∀ t, 0 ≤ t → s t = (X.M t).K.innerSupportFun
  factor : ∀ t, 0 ≤ t → η t = X.η t
  smooth : ∀ t, 0 ≤ t → ∀ u : Directions n, ContDiffAt ℝ ∞ s.uncurry (t,u.val)
  smooth_factor : ∀ t, 0 ≤ t → ContDiffAt ℝ ∞ η t
  equation : ∀ t, 0 ≤ t → ∀ u : Directions n, Space.dt s t u.val = X.v f ϕ t u

private theorem extended_support (hd : X.D = Ici 0) (H : X.SmoothTime) :
    ∃ s : ℝ → Ambient n → ℝ, (∀ t, 0 ≤ t → s t = (X.M t).K.innerSupportFun) ∧
      ∀ t, 0 ≤ t → ∀ u : Directions n, ContDiffAt ℝ ∞ s.uncurry (t,u.val) := by
  obtain ⟨T,hT,_,g,hg,hc⟩ := H 0 X.start
  let s := fun t => if 0 ≤ t then (X.M t).K.innerSupportFun else g t
  refine ⟨s,fun t ht => ite_eq_left ht,?_⟩
  intro t ht u
  rcases ht.eq_or_lt with he|hp
  · subst t
    apply (hc _ ⟨le_rfl,hT⟩ u).congr_of_eventuallyEq
    filter_upwards [(continuous_fst.tendsto (0,u.val)).eventually (gt_mem_nhds hT)] with p hp
    change s p.1 p.2 = g p.1 p.2
    by_cases h : 0 ≤ p.1
    · rw [hg _ ⟨h,hp⟩,Path.h,Path.homogeneous_support]
      simp only [s,ite_eq_left h]
    simp only [s,ite_eq_right h]
  obtain ⟨U,hU,_,k,hk,hk'⟩ := H t (hd.symm ▸ (show t ∈ Ici 0 from ht))
  apply (hk' t ⟨ht,hU⟩ u).congr_of_eventuallyEq
  filter_upwards [(continuous_fst.tendsto (t,u.val)).eventually (Ioo_mem_nhds hp hU)]
    with p hp'
  change s p.1 p.2 = k p.1 p.2
  rw [hk _ ⟨hp'.1.le,hp'.2⟩,Path.h,Path.homogeneous_support]
  simp only [s,ite_eq_left hp'.1.le]

theorem extension (hd : X.D = Ici 0) (H : X.SmoothTime)
    (he : ∀ t ∈ X.D, ∀ u, HasDerivWithinAt (fun z => X.h z u) (X.v f ϕ t u) X.D t)
    (A : Orlicz.Speed ϕ) : Nonempty (Extension X f ϕ) := by
  obtain ⟨s,h,hs⟩ := extended_support hd H
  have eqn (t) (ht : 0 ≤ t) (u : Directions n) : Space.dt s t u.val = X.v f ϕ t u := by
    have hu : UniqueDiffWithinAt ℝ X.D t := by rw [hd]; exact uniqueDiffOn_Ici _ _ ht
    have ht' : t ∈ X.D := by rwa [hd]
    apply hu.eq_deriv _ _ (he t ht' u)
    exact (Space.has_dt ((hs t ht u).differentiableAt (by simp))).hasDerivWithinAt.congr
      (fun r hr => by rw [h _ (X.times hr)]; rfl) (by rw [h _ ht]; rfl)
  obtain ⟨u⟩ := directions_nonempty n
  let η (t) := f u * ϕ (s t u.val) * radiusPolynomial n (data (s t) u.val) -
    Space.dt s t u.val / s t u.val
  refine ⟨s,η,h,?_,hs,?_,eqn⟩
  · intro t ht
    unfold η
    rw [eqn _ ht,h _ ht,Path.radius_polynomial,(X.M t).density]
    change f u * ϕ (X.h t u) * (X.M t).σ u - X.v f ϕ t u / X.h t u = X.η t
    have hp : X.h t u ≠ 0 := ((X.M t).pos u).ne'
    unfold Path.v velocity
    unfold Path.h at *
    field_simp
    ring
  intro t ht
  have hd' := hs t ht u
  have hp : 0 < s t u.val := by rw [h _ ht]; exact (X.M t).pos u
  have hz : data (s t) u.val ∈ rootDomain n := by
    rw [h _ ht]
    exact (Scalar.initial (X.M t)).2 u
  have hσ := (radiusPolynomial_smooth n hz).comp (t,u.val) (Path.data_smooth hd')
  have hc := (A.smooth.contDiffAt (Ioi_mem_nhds hp)).comp (t,u.val) hd'
  exact (((contDiffAt_const.mul hc).mul hσ).sub ((Space.smooth_dt hd').div hd' hp.ne')).comp
    (f:=fun r => (r,u.val)) t (contDiffAt_id.prodMk contDiffAt_const)

end Lift

end Orlicz
