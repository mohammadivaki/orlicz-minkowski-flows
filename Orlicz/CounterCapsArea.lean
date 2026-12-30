import Orlicz.CounterCapsDisk
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! # The cap integral and its circular averages -/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace Orlicz.Counter

set_option maxHeartbeats 600000
set_option synthInstance.maxSize 1024

open Metric
open scoped ENNReal

theorem circle_area : (area 1).real univ = 2 * Real.pi := by
  rw [Measure.toSphere_real_apply_univ,Measure.real,EuclideanSpace.volume_ball_fin_two]
  norm_num [Ambient,Real.pi_pos.le]

def angular (m : Plane → ℝ) (t : ℝ) :=
  ∫ u : Directions 1, m (Real.sqrt (2*t) • u.val) ∂area 1

theorem polar {m : Plane → ℝ} (hm : Continuous m) {F : ℝ → ℝ}
    (hF : Continuous F) (hz : ∀ s ≤ 0, F s = 0) {x : ℝ} (hx : 0 ≤ x) :
    (∫ z in disk x, m z * F (x-‖z‖^2/2)) =
      ∫ s in (0:ℝ)..x, angular m (x-s) * F s := by
  let ψ := fun z => m z * F (x-‖z‖^2/2)
  have he (z) (h : z ∉ disk x) : ψ z = 0 := by
    have hh := lt_of_not_ge (mt (mem_disk hx z).mpr h)
    unfold ψ
    rw [hz _ (sub_nonpos.mpr hh.le),mul_zero]
  have hi : Integrable ψ := by
    refine (integrableOn_iff_integrable_of_support_subset (s := disk x) ?_).mp
      ((show Continuous ψ by unfold ψ; fun_prop).continuousOn.integrableOn_compact
        (isCompact_closedBall _ _))
    exact fun z hz => by_contra fun h => hz (he z h)
  let G := fun t => angular m t * F (x-t)
  have hG : (∫ r in Ioi (0:ℝ), r * G (r^2/2)) = ∫ t in Ioi (0:ℝ), G t := by
    simpa [smul_eq_mul] using TauCeti.integral_Ioi_pow_smul_comp_add_sq (m := 2)
      (by decide) zero_lt_one 0 G
  have ht : (∫ s in (0:ℝ)..x, angular m (x-s) * F s) = ∫ t in Ioi (0:ℝ), G t := by
    have h₀ : (∫ s in (0:ℝ)..x, G (x-s)) = ∫ s in (0:ℝ)..x, angular m (x-s) * F s := by
      simp only [G,sub_sub_cancel]
    rw [← h₀,intervalIntegral.integral_comp_sub_left G, sub_self,sub_zero,
      intervalIntegral.integral_of_le hx]
    symm
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
    intro t ht
    have h : x ≤ t := le_of_not_ge fun h => ht.2 ⟨ht.1,h⟩
    simp [G,hz _ (sub_nonpos.mpr h)]
  rw [ht,← hG,setIntegral_eq_integral_of_forall_compl_eq_zero he,
    TauCeti.integral_eq_integral_Ioi_integral_toSphere ψ hi]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  have ha : Real.sqrt (2*(r^2/2)) = r := by
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),Real.sqrt_sq (le_of_lt hr)]
  simpa only [ψ,G,angular,ha,norm_smul,norm_dir,Real.norm_of_nonneg (le_of_lt hr),mul_one,
    smul_eq_mul,integral_mul_const] using
    (show r ^ (Module.finrank ℝ Plane - 1) * (angular m (r^2/2) * F (x-r^2/2)) =
      r * (angular m (r^2/2) * F (x-r^2/2)) by simp [Plane,Ambient])

namespace Chart

variable {ε : ℝ} (C : Chart ε)

theorem area_chart (hε : Small ε) :
    ∀ᶠ p in 𝓝 (0 : Param), 0 ≤ p.1 → ∀ (ℓ : Ambient 2 → ℝ) (F : ℝ → ℝ),
      (∀ s ≤ 0, F s = 0) →
      (∫ u : Directions 2, ℓ u.val * F (p.1-deficit ε p.1 p.2 u) ∂area 2) =
      ∫ z in disk p.1, C.jac (p,z) * ℓ (C.ψ (p,z)) * F (p.1-‖z‖^2/2) := by
  filter_upwards [C.slice_properties,C.cap_covers hε] with p hp hc hx ℓ F hF
  let U := fun z => C.ψ (p,z)
  have hi : InjOn U (disk p.1) := by
    intro z hz z' hz' h
    exact (hp z hz).1.symm.trans ((congrArg (front ε p) h).trans (hp z' hz').1)
  let D := fun v : Ambient 2 => (R+p.1)*(1-⟪e p.2,v⟫)-ε*cubic v
  let G := fun v => ℓ v * F (p.1-D v)
  have ha := TauCeti.integral_image_eq_integral_normDet_fderiv_smul (f := U)
    (show MeasurableSet (disk p.1) from measurableSet_closedBall)
    (fun z _ => (C.slice_smooth p).differentiable (by simp) z)
    (fun z hz => (hp z hz).2.2.2) hi G
  have hb := TauCeti.setIntegral_sphere_eq_smul_integral_toSphere (0 : Ambient 2) zero_lt_one G
  have hr : Module.finrank ℝ (Ambient 2) - 1 = Module.finrank ℝ Plane := by
    simp [Plane,Ambient]
  rw [hr, one_pow,one_smul] at hb
  simp only [one_smul,zero_add] at hb
  change (∫ u : Directions 2, G u.val ∂area 2) = _
  rw [← hb]
  refine Eq.trans ?_ (ha.trans ?_)
  · apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero isClosed_sphere.measurableSet
    · rintro _ ⟨z,hz,rfl⟩
      exact mem_sphere_zero_iff_norm.mpr (hp z hz).2.1
    intro v hv
    let u : Directions 2 := ⟨v,hv.1⟩
    have h : p.1 ≤ D v := le_of_not_gt fun h => hv.2 (hc hx u h)
    simp [G,hF _ (sub_nonpos.mpr h)]
  · apply setIntegral_congr_fun measurableSet_closedBall
    intro z hz
    let u : Directions 2 := ⟨U z,mem_sphere_zero_iff_norm.mpr (hp z hz).2.1⟩
    have h : D (U z) = ‖z‖^2/2 := by
      change deficit ε p.1 p.2 u = _
      rw [← front_norm u (hp z hz).2.2.1]
      change ‖front ε p (C.ψ (p,z))‖^2/2 = _
      rw [(hp z hz).1]
    change C.jac (p,z) * (ℓ (U z) * F (p.1-D (U z))) = _
    rw [h,← mul_assoc]

end Chart

end Orlicz.Counter
