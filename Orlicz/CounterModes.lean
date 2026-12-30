import Orlicz.CounterSpectrum
import Orlicz.CounterCapsEquator
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff NNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical ChristoffelMinkowski.Short
open TauCeti TauCeti.ParabolicSpaceTime
open ParabolicCurvature.Analysis
open MvPolynomial

namespace Orlicz.Counter.Time

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 750000

open ConvexBody ParabolicCurvature ParabolicCurvature.Evolution
namespace Spectrum

variable {F : Ambient 2 → ℝ} {a : Fin 2 → Ambient 2}
  {u : Directions 2} {d : ℕ} {p : MvPolynomial (Fin 3) ℝ}

theorem homog_smooth (d : ℕ) (p : MvPolynomial (Fin 3) ℝ) :
    Newton.Smooth (n := 2) (homogPolyExt d p) := by
  intro u
  exact (contDiffOn_homogPolyExt _ _).contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds
    (norm_ne_zero_iff.mp ((norm_dir u).trans_ne one_ne_zero)))

theorem trace_form (hF : ContDiffOn ℝ 2 F {0}ᶜ)
    (hh : ∀ x (c : ℝ), 0 ≤ c → F (c • x) = c * F x)
    (ha : Newton.Frame u.val a) :
    (∑ i, Newton.form F u.val (a i) (a i)) =
      LinearMap.trace ℝ (ℝ ∙ u.val)ᗮ (tangentialHessian F u.val) := by
  have hu : u.val ≠ 0 := norm_ne_zero_iff.mp ((norm_dir u).trans_ne one_ne_zero)
  have hc := hF.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hu)
  let A := (InnerProductSpace.toDual ℝ (Ambient 2)).toContinuousLinearEquiv
  have hd : fderiv ℝ (gradient F) u.val =
      A.symm.toContinuousLinearMap.comp (fderiv ℝ (fderiv ℝ F) u.val) :=
    (A.symm.toContinuousLinearMap.hasFDerivAt.comp u.val
      ((hc.fderiv_right le_rfl).differentiableAt one_ne_zero).hasFDerivAt).fderiv
  have he := inner_gradient_self_eq hF hh hu
  rw [← InnerProductSpace.toDual_apply_apply,toDual_gradient] at he
  have hi (v : Ambient 2) :
      Newton.form F u.val v v = ⟪fderiv ℝ (gradient F) u.val v,v⟫ := by
    rw [Newton.form,he,sub_self,zero_mul,add_zero,hd,ContinuousLinearMap.comp_apply]
    exact (congrArg (fun f : StrongDual ℝ (Ambient 2) => f v) (A.apply_symm_apply _)).symm
  simp_rw [hi]
  rw [← ha.trace,trace_tangentialHessian_eq_sum_inner hF hh u]
  simp [Newton.sphereTrace,Newton.project,fderiv_gradient_self hF hh hu,Newton.axes]

theorem trace_mode (hp : p ∈ harmonicSubmodule (Fin 3) ℝ d) (ha : Newton.Frame u.val a) :
    (∑ i, Newton.form (homogPolyExt d p) u.val (a i) (a i)) =
      value d * sphereEval p u := by
  rw [trace_form (contDiffOn_homogPolyExt _ _) (fun x _ hc =>
    homogPolyExt_smul_of_nonneg (mem_harmonicSubmodule_iff.mp hp).1 x hc) ha,
    trace_tangentialHessian_homogPolyExt hp]
  unfold value
  push_cast
  ring

theorem matrix_formula (ha : Newton.Frame u.val a) (F : Ambient 2 → ℝ) :
    Newton.density 2 F u =
      Newton.form F u.val (a 0) (a 0) * Newton.form F u.val (a 1) (a 1) -
      Newton.form F u.val (a 0) (a 1) * Newton.form F u.val (a 1) (a 0) := by
  rw [ha.density_eq]
  simp only [Newton.tensor,Newton.diag,Newton.scalar,Newton.step, Fin.sum_univ_two]
  norm_num
  ring

theorem form_base (ha : Newton.Frame u.val a) (i j : Fin 2) :
    Newton.form (base 0 0) u.val (a i) (a j) = if i = j then 1 else 0 := by
  unfold base
  rw [Newton.form_add_linear
    (show Newton.Smooth (Hext 0) from fun _ => (Hext_smooth _).contDiffAt),form_Hext,
    zero_mul,add_zero,ha.orth]

theorem density_mode (hp : p ∈ harmonicSubmodule (Fin 3) ℝ d) (u : Directions 2) :
    HasDerivAt (fun t : ℝ => Newton.density 2
      (fun x => base 0 0 x + t * homogPolyExt d p x) u) (value d * sphereEval p u) 0 := by
  obtain ⟨a,ha,_⟩ := Newton.principal_form Newton.smooth_one (principal_constant u zero_lt_one)
  let A (i j : Fin 2) := Newton.form (homogPolyExt d p) u.val (a i) (a j)
  let B (i j : Fin 2) (t : ℝ) := (if i = j then (1:ℝ) else 0) + t * A i j
  have hd (i j) : HasDerivAt (B i j) (A i j) 0 := by
    simpa only [one_mul,B] using (((hasDerivAt_id' (0:ℝ)).mul_const (A i j)).const_add
      (if i = j then (1:ℝ) else 0))
  have hh := ((hd 0 0).mul (hd 1 1)).sub ((hd 0 1).mul (hd 1 0))
  refine (hh.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).congr_deriv ?_
  · simp only [matrix_formula ha,Newton.form_affine (base_smooth _ _) (homog_smooth _ _),
      form_base ha,B,A,Pi.sub_apply,Pi.mul_apply]
  · rw [← trace_mode hp ha]
    simp [B,A,Fin.sum_univ_two]

theorem g_zero (u : Directions 2) : g 0 u = 1 := by
  obtain ⟨a,ha,_⟩ := Newton.principal_form Newton.smooth_one (principal_constant u zero_lt_one)
  rw [← base_density 0 0 u,matrix_formula ha]
  simp [form_base ha]

theorem small_zero : Small 0 := by
  refine ⟨le_rfl,by norm_num [R],fun u v => ?_⟩
  simp [form_Hext]

theorem x_zero : (0 : ℝ) ∈ Icc 0 R := ⟨le_rfl, by norm_num [R]⟩

theorem entry (u : Directions 2) : Hp 0 0 0 u ∈ Icc (1/2:ℝ) 2 := by
  have hh := Hp_bounds small_zero (le_refl 0) 0 u
  unfold R at hh
  constructor <;> linarith [hh.1,hh.2]

theorem weighted_mode {G : Point 2 → ℝ} (A : Scalar.Operator (f 0) (fun _ => 1) G)
    (hp : p ∈ harmonicSubmodule (Fin 3) ℝ d) (u : Directions 2) :
    (1 / Hp 0 0 0 u) * L G (base 0 0) (homogPolyExt d p) u = value d * sphereEval p u := by
  have he : f 0 u * Newton.density 2 (base 0 0) u = 1 := by
    rw [base_density,f_apply small_zero,g_zero]; norm_num
  have hh : 0 < Hp 0 0 0 u := lt_of_lt_of_le (by norm_num) (entry u).1
  rw [linearize A (base_smooth 0 0) (homog_smooth _ _) u (base_inside small_zero x_zero _ _) he
    (density_mode hp u),f_apply small_zero,g_zero,
    show base 0 0 u.val = Hp 0 0 0 u from rfl]
  field_simp

end Spectrum
end Orlicz.Counter.Time
