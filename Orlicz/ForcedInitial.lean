import Orlicz.LocalSupport
import ChristoffelMinkowski.LabelFlowNewton
import Orlicz.ForcedEvolution
/-! The construction extends the short-time argument in
`ParabolicCurvature.ParabolicLocal` and `ParabolicCurvature.Analysis`
to a perturbation of the initial support and a scalar function of time.
The linear solver is frozen at the limiting initial hypersurface. -/

noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff NNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical ChristoffelMinkowski.Short
open TauCeti TauCeti.ParabolicSpaceTime
open ParabolicCurvature.Analysis

namespace Orlicz.Forced

variable {α : ℝ≥0} {T : ℝ} {n : ℕ}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 900000

attribute [local instance] derivativesGroup derivativesSpace bilinearGroup bilinearSpace
  dualGroup dualSpace derivativesFinite

variable {s : Ambient n → ℝ} {G : Point n → ℝ} {U : Set (Point n)}



open Continuation LabelFlow

private theorem angular_bound (n : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Ambient n → E} {C : ℝ}, 0 < C →
    (∀ x : Directions n, ContDiffAt ℝ ∞ g x.val) →
    (∀ x : Directions n, ‖g x.val‖ ≤ C) → (∀ x : Directions n, ‖fderiv ℝ g x.val‖ ≤ C) →
    ∀ x y : Directions n, dist (g x.val) (g y.val) ≤ B*C*dist x y := by
  obtain ⟨D,hD⟩ := (compact_annulus n).exists_bound_of_continuousOn
    (f := fderiv ℝ unit) (fun _ hx =>
      ((unit_smooth (annulus_ne hx)).fderiv_right (m := ∞) (by simp)).continuousAt.continuousWithinAt)
  refine ⟨4*(1+|D|),by positivity,?_⟩
  intro E _ _ g C hC hs h₀ h₁ u v
  have hh (x : Ambient n) (hx : x ∈ belt n) : ContDiffAt ℝ ∞ g (unit x) :=
    hs ⟨_,unit_mem (annulus_ne hx)⟩
  have hd (x) (hx : x ∈ belt n) : DifferentiableAt ℝ (g ∘ unit) x :=
    ((hh x hx).comp x (unit_smooth (annulus_ne hx))).differentiableAt (by simp)
  have he (y : Directions n) : (g ∘ unit) y.val = g y.val := by simp [unit]
  rw [← he u,← he v,mul_assoc (4:ℝ)]
  apply belt_lip (by positivity) hd
  · intro x hx
    apply (h₀ ⟨_,unit_mem (annulus_ne hx)⟩).trans
    exact le_mul_of_one_le_left hC.le (le_add_of_nonneg_right (abs_nonneg _))
  intro x hx
  rw [fderiv_comp _ ((hh x hx).differentiableAt (by simp))
    ((unit_smooth (annulus_ne hx)).differentiableAt (by simp)),mul_comm (1+|D|)]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul (h₁ ⟨_,unit_mem (annulus_ne hx)⟩)
      (((hD x hx).trans (le_abs_self D)).trans (le_add_of_nonneg_left zero_le_one))
        (norm_nonneg _) hC.le)

variable {M : Surface n} {Y : ℕ → Surface n}
theorem small_jets (h : SmoothLimit atTop Y M) {C : ℝ} (hC : 0 < C) :
    ∀ᶠ i in atTop, ∀ x : Directions n,
      let g := (Y i).K.innerSupportFun - M.K.innerSupportFun
      ‖g x.val‖ ≤ C ∧ ‖fderiv ℝ g x.val‖ ≤ C ∧ ‖fderiv ℝ (fderiv ℝ g) x.val‖ ≤ C ∧
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ g)) x.val‖ ≤ C := by
  have he (m : ℕ) : ∀ᶠ i in atTop, ∀ x : Directions n,
      ‖iteratedFDeriv ℝ m ((Y i).K.innerSupportFun - M.K.innerSupportFun) x.val‖ ≤ C := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (h m) C hC] with i hi x
    rw [iteratedFDeriv_sub_apply ((Scalar.support_smooth (Y i) x).of_le (by simp))
      ((Scalar.support_smooth M x).of_le (by simp)),← dist_eq_norm,dist_comm]
    exact (hi x.val x.prop).le
  filter_upwards [he 0,he 1,he 2,he 3] with i h₀ h₁ h₂ h₃ x
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [norm_iteratedFDeriv_zero] using h₀ x
  · simpa only [norm_iteratedFDeriv_one] using h₁ x
  · rw [← norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv]
    exact h₂ x
  · rw [← norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_fderiv]
    exact h₃ x

theorem initial_small (h : SmoothLimit atTop Y M) (hα : 0 < α) (hα₁ : α ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ T : ℝ, ∃ V : Jets n α T, ‖V‖ ≤ ε ∧
      ∀ p, V p = data (Y i).K.innerSupportFun p.val.space.val - data M.K.innerSupportFun p.val.space.val := by
  obtain ⟨B,hB,hb⟩ := angular_bound n
  obtain ⟨K,hK,he⟩ := static_smooth hα hα₁ (f := ParabolicCurvature.Analysis.lift (n := n))
    fun _ => (lift_cd n).contDiffAt
  let C := ε / (K * (3+B))
  have hC : 0 < C := by unfold C; positivity
  filter_upwards [small_jets h hC] with i hi T
  let g := (Y i).K.innerSupportFun - M.K.innerSupportFun
  have hs : Newton.Smooth g := fun x => (Scalar.support_smooth (Y i) x).sub (Scalar.support_smooth M x)
  obtain ⟨J,hj,hJ⟩ : ∃ J : Field n α T (Derivatives n), (∀ p, J p = jet g p.val.space.val) ∧
      ‖J‖ ≤ C + (2*C + B*C) := by
    apply static_holder hα hα₁ T (fun x => jet g x.val) hC.le (by positivity)
    · intro x
      rw [jet,Prod.norm_def,Prod.norm_def]
      exact max_le (hi x).1 (max_le (hi x).2.1 (hi x).2.2.1)
    intro u v
    rw [jet,jet,Prod.dist_eq,Prod.dist_eq]
    have hd (x) := (hs x).fderiv_right (m := ∞) (by simp)
    exact max_le (hb hC hs (fun x => (hi x).1) (fun x => (hi x).2.1) u v)
      (max_le (hb hC hd (fun x => (hi x).2.1) (fun x => (hi x).2.2.1) u v)
        (hb hC (fun x => (hd x).fderiv_right (m := ∞) (by simp))
          (fun x => (hi x).2.2.1) (fun x => (hi x).2.2.2) u v))
  obtain ⟨W,hw,hW⟩ := he T
  refine ⟨(ContinuousLinearMap.id ℝ (Derivatives n →L[ℝ] Point n)).compHolder₂ W J,
    (ContinuousLinearMap.norm_id_compHolder₂_apply_le W J).trans
      ((mul_le_mul hW hJ (norm_nonneg _) hK.le).trans ?_),fun p => ?_⟩
  · rw [show K * (C + (2*C+B*C)) = K*(3+B)*C by ring]
    exact (mul_div_cancel₀ ε (by positivity : K*(3+B) ≠ 0)).le
  simp only [ContinuousLinearMap.compHolder₂_apply,ContinuousLinearMap.id_apply,hw,hj]
  rw [data_eq,data_eq,add_sub_add_left_eq_sub,← delta_sub
    ((Scalar.support_smooth (Y i) _).of_le (by simp)) ((Scalar.support_smooth M _).of_le (by simp))]
  rfl

end Orlicz.Forced
