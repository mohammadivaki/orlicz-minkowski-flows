import Orlicz.CounterTimeApprox
import Orlicz.CounterTimeOperator
import Orlicz.CounterVolGramBase

/-! # Weighted self-adjointness of the linearized operator -/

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

variable {ε x y : ℝ} {G : Point 2 → ℝ} {v w : Ambient 2 → ℝ}

theorem Hp_pos (hε : Small ε) (hx : x ∈ Icc 0 R) (y : ℝ) (u : Directions 2) :
    0 < Hp ε x y u := (base_inside hε hx y u).2.1

theorem weight_cont (hε : Small ε) (hx : x ∈ Icc 0 R) (y : ℝ) :
    Continuous (Counter.weight ε (x,y)) :=
  (g ε).continuous.div (Hp ε x y).continuous (fun u => (Hp_pos hε hx y u).ne')

theorem rate_smooth (hε : Small ε) (hx : x ∈ Icc 0 R)
    (A : Scalar.Operator (f ε) (fun _ => 1) G) (y : ℝ) :
    SmoothRate (rate G (base ε (x,y))) := by
  intro u
  have hc := A.smooth.contDiffAt ((rootDomain_open 2).mem_nhds (base_inside hε hx y u))
  exact (hc.fderiv_right (m:=∞) (by simp)).comp u.val (data_cd (base_smooth _ _) u)

theorem weighted_L (hε : Small ε) (hx : x ∈ Icc 0 R)
    (A : Scalar.Operator (f ε) (fun _ => 1) G)
    {B : WeakLimit.Support (Ambient 2) 2} (hB : B.s = base ε (x,y))
    (hw : Newton.Smooth w) (u : Directions 2) :
    Counter.weight ε (x,y) u * L G (base ε (x,y)) w u = Newton.operator B 1 w u := by
  have h := Newton.density_derivative B 1 hw u
  rw [hB] at h
  have he : f ε u * Newton.density 2 (base ε (x,y)) u = 1 := by
    rw [base_density,f_apply hε,one_div,inv_mul_cancel₀ (g_pos hε u).ne']
  rw [linearize A (base_smooth _ _) hw u (base_inside hε hx _ _) he h,
    base_value,Counter.weight,f_apply hε]
  have hg := (g_pos hε u).ne'
  have hh := (Hp_pos hε hx y u).ne'
  dsimp
  field_simp

private theorem symmetry_smooth (hε : Small ε) (hx : x ∈ Icc 0 R)
    (A : Scalar.Operator (f ε) (fun _ => 1) G) (y : ℝ)
    (hv : Newton.Smooth v) (hw : Newton.Smooth w) :
    (∫ u, Counter.weight ε (x,y) u * v u.val * L G (base ε (x,y)) w u ∂area 2) =
    ∫ u, Counter.weight ε (x,y) u * w u.val * L G (base ε (x,y)) v u ∂area 2 := by
  obtain ⟨B,hB,_⟩ := support_model (base_smooth ε (x,y)) (fun u => (base_inside hε hx y u).2)
  let Z : Newton.Tests 2 (ℝ × ℝ) := {
    F := {
      toFun := fun a u => a.1 * v u + a.2 * w u
      map_add' := by intros; funext; simp; ring
      map_smul' := by intros; funext; simp; ring }
    smooth := fun _ u => (contDiffAt_const.mul (hv u)).add (contDiffAt_const.mul (hw u)) }
  have he := (Newton.data B Z (Newton.stokes 2) 1).symmetricVariation (1,0) (0,1)
  have h₁ : Z.F (1,0) = v := by funext u; change 1 * v u + 0 * w u = _; ring
  have h₂ : Z.F (0,1) = w := by funext u; change 0 * v u + 1 * w u = _; ring
  change (∫ x, Z.F (1,0) x.val * Newton.operator B 1 (Z.F (0,1)) x ∂area 2) =
    ∫ x, Z.F (0,1) x.val * Newton.operator B 1 (Z.F (1,0)) x ∂area 2 at he
  rw [h₁,h₂] at he
  simp_rw [← weighted_L hε hx A hB hw,← weighted_L hε hx A hB hv] at he
  simpa only [mul_assoc,mul_comm,mul_left_comm] using he

theorem δ_cont {w : Ambient n → ℝ} (hw : ∀ u : Directions n, ContDiffAt ℝ 2 w u.val) :
    Continuous (fun u : Directions n => delta w u.val) := by
  apply continuous_iff_continuousAt.mpr
  intro u
  have hc : ContinuousAt (jet w) u.val := by
    have h := (hw u).fderiv_right (m:=1) (by decide)
    exact (hw u).continuousAt.prodMk
      (h.continuousAt.prodMk (h.fderiv_right (m:=0) (by decide)).continuousAt)
  exact ((lift_cd n).continuous.continuousAt.clm_apply hc).comp (f:=Subtype.val)
    continuous_subtypeVal.continuousAt

theorem rate_cont {D : Ambient n → Rate n} (hd : SmoothRate D) :
    Continuous (fun u : Directions n => D u.val) :=
  continuous_iff_continuousAt.mpr fun u => (hd u).continuousAt.comp
    (f:=Subtype.val) continuous_subtypeVal.continuousAt

theorem δ_value (v : Ambient n → ℝ) (x : Ambient n) :
    (ParabolicCurvature.Analysis.delta v x).1.2.1 = v x := rfl

private theorem symmetry_limit (hε : Small ε) (hx : x ∈ Icc 0 R)
    (A : Scalar.Operator (f ε) (fun _ => 1) G) (y : ℝ)
    (hv : ∀ u : Directions 2, ContDiffAt ℝ 2 v u.val)
    (hw : ∀ u : Directions 2, ContDiffAt ℝ 2 w u.val)
    {V W : ℕ → Ambient 2 → ℝ} (hV : ∀ i, Newton.Smooth (V i)) (hW : ∀ i, Newton.Smooth (W i))
    (hV' : ∀ u : Directions 2, Tendsto (fun z : ℕ × Directions 2 => delta (V z.1) z.2.val)
      (atTop ×ˢ 𝓝 u) (𝓝 (delta v u.val)))
    (hW' : ∀ u : Directions 2, Tendsto (fun z : ℕ × Directions 2 => delta (W z.1) z.2.val)
      (atTop ×ˢ 𝓝 u) (𝓝 (delta w u.val))) :
    Tendsto (fun i => ∫ u, Counter.weight ε (x,y) u * V i u.val * L G (base ε (x,y)) (W i) u ∂area 2)
      atTop (𝓝 (∫ u, Counter.weight ε (x,y) u * v u.val * L G (base ε (x,y)) w u ∂area 2)) := by
  let c := Counter.weight ε (x,y)
  let d := rate G (base ε (x,y))
  let Φ (z : Directions 2 × Point 2 × Point 2) := c z.1 * z.2.1.1.2.1 * d z.1.val z.2.2
  have hc : Continuous Φ :=
    ((weight_cont hε hx y |>.comp continuous_fst).mul
      continuous_snd.fst.fst.snd.fst).mul
      (((rate_cont (rate_smooth hε hx A y)).comp continuous_fst).clm_apply continuous_snd.snd)
  apply integral_limit
  · intro i
    have hh := hc.comp (continuous_id.prodMk ((δ_cont (w:=V i) fun u => (hV i u).of_le (by simp)).prodMk
      (δ_cont (w:=W i) fun u => (hW i u).of_le (by simp))))
    simpa only [Function.comp_def,Φ,c,d,δ_value,id_eq,Analysis.rate,L] using! hh
  · have hh := hc.comp (continuous_id.prodMk ((δ_cont hv).prodMk (δ_cont hw)))
    simpa only [Function.comp_def,Φ,c,d,δ_value,id_eq,Analysis.rate,L] using! hh
  · intro u
    have hh := (hc.tendsto (u,delta v u.val,delta w u.val)).comp
      (tendsto_snd.prodMk_nhds ((hV' u).prodMk_nhds (hW' u)))
    simpa only [Function.comp_def,Φ,c,d,δ_value,id_eq,Analysis.rate,L] using! hh

theorem symmetry (hε : Small ε) (hx : x ∈ Icc 0 R)
    (A : Scalar.Operator (f ε) (fun _ => 1) G) (y : ℝ)
    (hv : ∀ u : Directions 2, ContDiffAt ℝ 2 v u.val)
    (hw : ∀ u : Directions 2, ContDiffAt ℝ 2 w u.val) :
    (∫ u, Counter.weight ε (x,y) u * v u.val * L G (base ε (x,y)) w u ∂area 2) =
    ∫ u, Counter.weight ε (x,y) u * w u.val * L G (base ε (x,y)) v u ∂area 2 := by
  obtain ⟨V,hV,hV'⟩ := smooth_approx hv
  obtain ⟨W,hW,hW'⟩ := smooth_approx hw
  refine tendsto_nhds_unique (symmetry_limit hε hx A y hv hw hV hW hV' hW')
    ((symmetry_limit hε hx A y hw hv hW hV hW' hV').congr ?_)
  exact fun i => symmetry_smooth hε hx A y (hW i) (hV i)

end Orlicz.Counter.Time
