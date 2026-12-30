import Orlicz.CounterTimeFamily
import Orlicz.CounterTimePost
import Orlicz.CounterChartBase

/-! # The uniform linear response for small perturbations and translations -/

noncomputable section

open Set Metric Filter Topology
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

variable {α : ℝ≥0} {T : ℝ} {n : ℕ}

open MeasureTheory ParabolicCurvature ParabolicCurvature.Evolution

theorem cylinder {T : ℝ} (hα : 0 < α) (hα₁ : α < 1) :
    ∃ Z : Parameter → Jets 2 α T, ContDiff ℝ ∞ Z ∧
      ∀ p u, Z p u = data (base p.1 p.2) u.val.space.val := by
  have hh : Newton.Smooth (fun _ : Ambient 2 => (0:ℝ)) := fun _ => contDiffAt_const
  obtain ⟨_,_,hd⟩ := static_smooth hα hα₁.le (data_cd hh)
  obtain ⟨b,hb,_⟩ := hd T
  refine ⟨fun p => b + Static (Chart.lift α p.1 p.2),
    contDiff_const.add (Static.contDiff.comp (Chart.lift_smooth α)),fun p u => ?_⟩
  rw [HolderSpace.add_apply,Static_apply,hb,(Chart.lift_rep hα hα₁.le _ _).2]
  have he := data_add ((hh u.val.space).of_le (by simp))
    ((base_smooth p.1 p.2 u.val.space).of_le (by simp))
  simpa only [zero_add] using he.symm

abbrev Bundle (α : ℝ≥0) (T : ℝ) :=
  HolderSpace α (Cyl (Directions 2) T) (ℝ × Point 2)

def argument (Z : Parameter → Jets 2 α T) (p : Parameter) : Bundle α T :=
  HolderSpace.prodMkL (HolderSpace.constL p.1,Z p)

theorem argument_smooth {Z : Parameter → Jets 2 α T} (hZ : ContDiff ℝ ∞ Z) :
    ContDiff ℝ ∞ (argument Z) :=
  HolderSpace.prodMkL.contDiff.comp ((HolderSpace.constL.contDiff.comp contDiff_fst).prodMk hZ)

theorem argument_apply (Z : Parameter → Jets 2 α T) (p : Parameter) (u : Cyl (Directions 2) T) :
    argument Z p u = (p.1,Z p u) := by simp [argument]

def increment : Jets 2 α T →L[ℝ] Bundle α T :=
  HolderSpace.compLeftL (ContinuousLinearMap.inr ℝ ℝ (Point 2))

theorem increment_apply (b : Jets 2 α T) (u : Cyl (Directions 2) T) :
    increment b u = (0,b u) := rfl

variable {Q : Point 2 → ℝ} {Z : Parameter → Jets 2 α T}

theorem family_rate (hQ : Scalar.Operator (1:Profile 2) (fun _ => 1) Q)
    (z : ℝ × Point 2) (hz : z ∈ jointlyPositive) (b : Point 2) :
    fderiv ℝ (family Q).uncurry z (0,b) = fderiv ℝ (family Q z.1) z.2 b := by
  have hh := ((family_smooth hQ).contDiffAt (jointlyPositive_open.mem_nhds hz)).differentiableAt
    (by simp)
  have he := hh.hasFDerivAt.comp z.2
    ((hasFDerivAt_const (𝕜:=ℝ) z.1 z.2).prodMk (hasFDerivAt_id z.2))
  exact (congrArg (fun L : Point 2 →L[ℝ] ℝ => L b) he.fderiv).symm

theorem rates_near (hQ : Scalar.Operator (1:Profile 2) (fun _ => 1) Q)
    (hc : ContDiff ℝ ∞ Z) (hz : ∀ p u, Z p u = data (base p.1 p.2) u.val.space.val) :
    ∃ B : Parameter → Rates 2 α T, Continuous B ∧
      ∀ᶠ p in 𝓝 (0:Parameter), Acts (rate (family Q p.1) (base p.1 p.2)) (B p) := by
  let A := Set.range (fun u : Directions 2 => ((0:ℝ),data (base 0 0) u.val))
  have hA : IsCompact A := isCompact_range (continuous_const.prodMk
    (continuous_iff_continuousAt.mpr fun x =>
      (data_cd (base_smooth 0 0) x).continuousAt.comp (f:=Subtype.val)
        continuous_subtypeVal.continuousAt))
  have hi : A ⊆ jointlyPositive := by
    rintro _ ⟨u,rfl⟩
    have hh := base_inside origin_small origin_x 0 u
    exact ⟨hh,volumeFactor_pos origin_small hh.1⟩
  have he (u) : argument Z 0 u ∈ A := ⟨u.val.space,by rw [argument_apply,hz]; rfl⟩
  obtain ⟨P,r,L,hP⟩ := near_exists jointlyPositive_open (family_smooth hQ) hA hi he
  refine ⟨fun p => (fderiv ℝ P (argument Z p)).comp increment,
    ((hP.smooth.fderiv_right (m:=∞) (by simp)).continuous.comp
      (argument_smooth hc).continuous).clm_comp continuous_const,?_⟩
  filter_upwards [((argument_smooth hc).continuous.tendsto 0).eventually
    (closedBall_mem_nhds _ hP.positive)] with p hp
  rw [dist_eq_norm] at hp
  intro b u
  rw [ContinuousLinearMap.comp_apply,hP.rate _ hp,increment_apply,
    family_rate hQ _ (hP.inside _ hp u),argument_apply,hz]
  rfl

structure Plan (α : ℝ≥0) (T : ℝ) where
  G : ℝ → Point 2 → ℝ
  Z : Parameter → Jets 2 α T
  B : Parameter → Rates 2 α T
  W : Parameter → Solver 2 α T
  operator : ∀ {ε}, Small ε → Scalar.Operator (f ε) (fun _ => 1) (G ε)
  smooth : ContDiff ℝ ∞ Z
  value : ∀ p u, Z p u = data (base p.1 p.2) u.val.space.val
  cont : Continuous B
  regular : ∀ᶠ p in 𝓝 (0:Parameter),
    ContinuousAt W p ∧ Acts (rate (G p.1) (base p.1 p.2)) (B p) ∧
    LinearSolves (rate (G p.1) (base p.1 p.2)) (W p)

theorem plan_from (hα : 0 < α) (hα₁ : α < 1) (hT : 0 < T)
    {Q : Point 2 → ℝ} (hQ : Scalar.Operator (1:Profile 2) (fun _ => 1) Q) :
    ∃ plan : Plan α T, plan.G = family Q := by
  obtain ⟨Z,hZ,hz⟩ := cylinder (T:=T) hα hα₁
  obtain ⟨B,hB,hb⟩ := rates_near hQ hZ hz
  have h₀ := family_operator hQ origin_small
  obtain ⟨W,K,hK,hw⟩ := finite_solver_near (B:=B)
    (D:=fun p : Parameter => rate (family Q p.1) (base p.1 p.2))
    (i:=0) hT (rate_smooth origin_small origin_x h₀ 0)
    (rate_elliptic origin_small origin_x h₀ 0) hα hα₁ hB hb
  refine ⟨⟨family Q,Z,B,W,fun h => family_operator hQ h,hZ,hz,hB,?_⟩,rfl⟩
  filter_upwards [hb,hw] with p hp hp'
  exact ⟨hp'.1,hp,hp'.2.2⟩

theorem plan_exists (hα : 0 < α) (hα₁ : α < 1) (hT : 0 < T) :
    Nonempty (Plan α T) := by
  obtain ⟨Q,hQ⟩ := uniform_operator
  obtain ⟨plan,_⟩ := plan_from hα hα₁ hT hQ
  exact ⟨plan⟩

end Orlicz.Counter.Time
