import Orlicz.CounterChartBase

/-! # The weighted pairings as smooth families of bounded functionals -/

noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff NNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical ChristoffelMinkowski.Short
open TauCeti TauCeti.ParabolicSpaceTime
open ParabolicCurvature.Analysis

namespace Orlicz.Counter.Time

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000

attribute [local instance] derivativesGroup derivativesSpace bilinearGroup bilinearSpace
  dualGroup dualSpace derivativesFinite

variable {α : ℝ≥0} {ε : ℝ} {p : ℝ × ℝ} {b : Space 2 α} {w : Ambient 2 → ℝ}

namespace Chart

/-- On the two-sphere the density is a quadratic polynomial in the perturbation. -/
theorem density_interpolate (ε : ℝ) :
    g ε = g 0 + (ε/2) • (g 1 - g (-1)) + (ε^2/2) • (g 1 + g (-1) - 2 • g 0) := by
  ext u
  obtain ⟨a,ha,_⟩ := Newton.principal_form Newton.smooth_one (principal_constant u zero_lt_one)
  have he (r : ℝ) : g r u = Newton.density (1+1) (Hext r) u := rfl
  simp only [add_apply,sub_apply,smul_apply,
    smul_eq_mul,two_smul,he,ha.density_eq,form_Hext,Newton.tensor,Newton.diag,Newton.scalar,
    Newton.step,Fin.sum_univ_two]
  norm_num
  ring

theorem density_smooth : ContDiff ℝ ∞ g := by
  conv => arg 3; rw [show g = fun ε => g 0 + (ε/2) • (g 1 - g (-1)) +
    (ε^2/2) • (g 1 + g (-1) - 2 • g 0) from funext density_interpolate]
  fun_prop

def integralL : Profile 2 →L[ℝ] ℝ :=
  let L : Profile 2 →ₗ[ℝ] ℝ := {
    toFun := fun f => ∫ u, f u ∂area 2
    map_add' := fun f g => integral_add
      (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    map_smul' := fun c f => integral_const_mul c (fun u => f u) }
  L.mkContinuous ((area 2).real univ) fun f => by
    rw [mul_comm]
    exact norm_integral_le_of_norm_le_const (ae_of_all _ f.norm_coe_le_norm)

def pairing (α : ℝ≥0) (v : Profile 2) : Space 2 α →L[ℝ] ℝ :=
  integralL.comp ((ContinuousLinearMap.mul ℝ (Profile 2) v).comp (value α))

theorem pairing_apply (v : Profile 2) (b : Space 2 α) :
    pairing α v b = ∫ u, v u * value α b u ∂area 2 := rfl

theorem pairing_smooth (α : ℝ≥0) : ContDiff ℝ ∞ (pairing α) :=
  (contDiff_const (c:=integralL)).clm_comp
    ((ContinuousLinearMap.mul ℝ (Profile 2)).contDiff.clm_comp (contDiff_const (c:=value α)))

def ratio (ε : ℝ) (p : ℝ × ℝ) : Profile 2 :=
  g ε * Ring.inverse (Hp ε p.1 p.2)

theorem ratio_apply (hh : ∀ u, 0 < Hp ε p.1 p.2 u) (u : Directions 2) :
    ratio ε p u = Counter.weight ε p u := by
  have hi := (ContinuousMap.isUnit_iff_forall_ne_zero (Hp ε p.1 p.2)).mpr
    (fun u => (hh u).ne')
  have he := Ring.mul_inverse_cancel _ hi
  have he' := congrArg (fun v : Profile 2 => v u) he
  rw [ratio,mul_apply,Counter.weight,eq_div_iff (hh u).ne']
  simp only [mul_apply,one_apply] at he'
  rw [mul_assoc,mul_comm _ (Hp ε p.1 p.2 u),he',mul_one]

theorem ratio_smooth (hh : ∀ u, 0 < Hp ε p.1 p.2 u) :
    ContDiffAt ℝ ∞ (fun z : ℝ × ℝ × ℝ => ratio z.1 z.2) (ε,p) := by
  have hs : ContDiff ℝ ∞ (fun z : ℝ × ℝ × ℝ => Hp z.1 z.2.1 z.2.2) := by
    simp_rw [← value_lift (α:=1) zero_lt_one le_rfl]
    exact (value 1).contDiff.comp (lift_smooth 1)
  have hi := (ContinuousMap.isUnit_iff_forall_ne_zero (Hp ε p.1 p.2)).mpr
    (fun u => (hh u).ne')
  have hh' : ContDiffAt ℝ ∞ Ring.inverse (Hp ε p.1 p.2) :=
    contDiffAt_ringInverse ℝ hi.unit
  exact (density_smooth.comp contDiff_fst).contDiffAt.mul
    (hh'.comp (f:=fun z : ℝ × ℝ × ℝ => Hp z.1 z.2.1 z.2.2) (ε,p) hs.contDiffAt)

def mean (α : ℝ≥0) (ε : ℝ) : Space 2 α →L[ℝ] ℝ := pairing α (g ε)

def mass (ε : ℝ) (p : ℝ × ℝ) : ℝ := integralL (g ε * Hp ε p.1 p.2)

def positive (α : ℝ≥0) (ε : ℝ) (p : ℝ × ℝ) : Space 2 α →L[ℝ] ℝ :=
  (mass ε p)⁻¹ • mean α ε

def moment (α : ℝ≥0) (ε : ℝ) (p : ℝ × ℝ) (i : Fin 2) : Space 2 α →L[ℝ] ℝ :=
  pairing α (ratio ε p * value α (dir α p i))

theorem mass_smooth : ContDiff ℝ ∞ (fun z : ℝ × ℝ × ℝ => mass z.1 z.2) := by
  unfold mass
  simp_rw [← value_lift (α:=1) zero_lt_one le_rfl]
  exact integralL.contDiff.comp ((density_smooth.comp contDiff_fst).mul
    ((value 1).contDiff.comp (lift_smooth 1)))

theorem positive_smooth (α : ℝ≥0) (hm : mass ε p ≠ 0) :
    ContDiffAt ℝ ∞ (fun z : ℝ × ℝ × ℝ => positive α z.1 z.2) (ε,p) :=
  by
    have hs : ContDiff ℝ ∞ (fun z : ℝ × ℝ × ℝ => mean α z.1) :=
      (pairing_smooth α).comp (density_smooth.comp contDiff_fst)
    have h : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ × ℝ => (mass z.1 z.2)⁻¹) (ε,p) :=
      (mass_smooth.contDiffAt (x:=(ε,p))).inv hm
    exact h.smul hs.contDiffAt

theorem moment_smooth (α : ℝ≥0) (hh : ∀ u, 0 < Hp ε p.1 p.2 u) (i : Fin 2) :
    ContDiffAt ℝ ∞ (fun z : ℝ × ℝ × ℝ => moment α z.1 z.2 i) (ε,p) :=
  (pairing_smooth α).contDiffAt.comp (ε,p)
    ((ratio_smooth hh).mul ((value α).contDiff.comp
      ((dir_smooth α i).comp contDiff_snd)).contDiffAt)

end Chart

end Orlicz.Counter.Time
