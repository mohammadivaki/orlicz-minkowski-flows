import Orlicz.CounterCapsSurface
import Orlicz.CounterVolBase
import Orlicz.LocalJet
import ChristoffelMinkowski.Stokes

/-! # The plateau operator at the translates of H

On the two-sphere the positive mode can be written explicitly. It is
the translated support itself, with eigenvalue two. Translations have
eigenvalue zero.
-/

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

variable {ε x y : ℝ} {ϕ : ℝ → ℝ} {G : Point 2 → ℝ}

/-- The fixed extension used for all coordinate calculations. -/
def base (ε : ℝ) (p : ℝ × ℝ) (u : Ambient 2) :=
  Hext ε u + ⟪(R+p.1) • e p.2,u⟫

theorem base_value (ε x y : ℝ) (u : Directions 2) :
    base ε (x,y) u.val = Hp ε x y u := rfl

theorem base_smooth (ε : ℝ) (p : ℝ × ℝ) : Newton.Smooth (base ε p) :=
  fun _ => (Hext_smooth ε).contDiffAt.add (contDiffAt_const.inner ℝ contDiffAt_id)

theorem base_density (ε : ℝ) (p : ℝ × ℝ) (u : Directions 2) :
    Newton.density 2 (base ε p) u = g ε u :=
  Newton.density_add_linear 2 (fun _ => (Hext_smooth ε).contDiffAt) _ _

theorem base_inside (hε : Small ε) (hx : x ∈ Icc 0 R) (y : ℝ) (u : Directions 2) :
    data (base ε (x,y)) u.val ∈ rootDomain 2 := by
  refine ⟨norm_ne_zero_iff.mp ((norm_dir u).trans_ne one_ne_zero),?_,fun v hv => ?_⟩
  · exact lt_of_lt_of_le (by unfold R at *; linarith [hx.2] : 0 < 1-(R+x))
      (Hp_bounds hε hx.1 y u).1
  change ⟪u.val,v.val⟫ = 0 at hv
  change 0 < ⟪v.val,(Short.state (base ε (x,y)) u.val).2.2 v.val⟫
  rw [Short.state_form _ _ _ _ hv hv]
  unfold base
  rw [Newton.form_add_linear
    (show Newton.Smooth (Hext ε) from fun _ => (Hext_smooth ε).contDiffAt)]
  exact hε.form u v

theorem plateau (hε : Small ε) :
    ∃ G, Scalar.Operator (f ε) (fun _ => 1) G :=
  Scalar.operator_exists (by decide : 0 < 2) (f_smooth hε) (f_pos hε)
    ⟨contDiffOn_const,fun _ _ => one_pos⟩

theorem operator_value (A : Scalar.Operator (f ε) ϕ G)
    {s : Ambient 2 → ℝ} (hs : Newton.Smooth s)
    (u : Directions 2) (hu : data s u.val ∈ rootDomain 2) :
    G (data s u.val) = f ε u * s u.val * ϕ (s u.val) * Newton.density 2 s u - s u.val := by
  obtain ⟨r,hr⟩ := principal_radii hs u hu.2
  obtain ⟨a,ha,he⟩ := Newton.principal_form hs hr
  have hh : Radii (data s u.val) r := by
    refine ⟨hr.1,a,ha,?_⟩
    rw [← he]
    funext i j
    exact Short.state_form _ _ _ _ (ha.normal i) (ha.normal j)
  rw [A.value _ hu r hh (norm_dir u),Newton.density_eq 2 hs hr]
  change Paper.radial (f ε) u.val * _ * _ * _ - _ = _
  rw [Paper.radial_val]
  rfl

theorem base_speed (hε : Small ε) (hx : x ∈ Icc 0 R)
    (A : Scalar.Operator (f ε) ϕ G) (y : ℝ) (u : Directions 2) :
    G (data (base ε (x,y)) u.val) = Hp ε x y u * (ϕ (Hp ε x y u) - 1) := by
  rw [operator_value A (base_smooth _ _) u (base_inside hε hx y u),
    base_density,base_value,f_apply hε]
  have h := (g_pos hε u).ne'
  field_simp

theorem residual (hε : Small ε) (hx : x ∈ Icc 0 R)
    (A : Scalar.Operator (f ε) ϕ G) {F : ℝ → Pair}
    (hϕ : ∀ t ∈ Icc (1/2:ℝ) (3/2), ϕ t = 1 / (1 + deriv (J F) t))
    (hJ : ∀ t ∈ Icc (1/2:ℝ) (3/2), |deriv (J F) t| ≤ 1/2)
    (y : ℝ) (u : Directions 2) :
    G (data (base ε (x,y)) u.val) =
      -(Hp ε x y u * deriv (J F) (Hp ε x y u)) / (1 + deriv (J F) (Hp ε x y u)) := by
  have hi := Hp_bounds hε hx.1 y u
  have hm : Hp ε x y u ∈ Icc (1/2:ℝ) (3/2) := by
    unfold R at *
    constructor <;> linarith [hx.2,hi.1,hi.2]
  have hn : (1 + deriv (J F) (Hp ε x y u)) ≠ 0 :=
    ne_of_gt (by linarith [(abs_le.mp (hJ _ hm)).1])
  rw [base_speed hε hx A,hϕ _ hm]
  field_simp
  ring

/-- Linearized jet operator restricted to a spherical test function. -/
def L (G : Point 2 → ℝ) (s w : Ambient 2 → ℝ) (u : Directions 2) :=
  fderiv ℝ G (data s u.val) (delta w u.val)

variable {s w : Ambient 2 → ℝ}

theorem linearize (A : Scalar.Operator (f ε) (fun _ => 1) G)
    (hs : Newton.Smooth s) (hw : Newton.Smooth w) (u : Directions 2)
    (hu : data s u.val ∈ rootDomain 2)
    (he : f ε u * Newton.density 2 s u = 1) {r : ℝ}
    (hr : HasDerivAt (fun t : ℝ => Newton.density 2 (fun v => s v + t * w v) u) r 0) :
    L G s w u = f ε u * s u.val * r := by
  let a := data s u.val
  let b := delta w u.val
  have hv := (A.smooth.contDiffAt ((rootDomain_open 2).mem_nhds hu)).differentiableAt
    (by simp)
  have hc : HasDerivAt (fun t : ℝ => G (a+t • b)) (L G s w u) 0 :=
    hv.hasFDerivAt.hasLineDerivAt b
  have ha : HasDerivAt (fun t : ℝ => s u.val + t * w u.val) (w u.val) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (w u.val)).const_add (s u.val)
  have hh := ((ha.const_mul (f ε u)).mul hr).sub ha
  have hj (t : ℝ) : data (fun v => s v + t * w v) u.val = a+t • b := by
    rw [data_add ((hs u).of_le (by simp)) ((contDiffAt_const.mul (hw u)).of_le (by simp)),
      delta_smul ((hw u).of_le (by simp))]
  have hi : ∀ᶠ t : ℝ in 𝓝 0, a + t • b ∈ rootDomain 2 := by
    have hc' : Continuous (fun t : ℝ => a+t • b) :=
      continuous_const.add (continuous_id.smul continuous_const)
    apply hc'.continuousAt.eventually
    exact (rootDomain_open 2).mem_nhds (show a + (0:ℝ) • b ∈ rootDomain 2 by rw [← hj]; simpa using hu)
  apply hc.unique
  refine (hh.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [hi] with t ht
    have hg : Newton.Smooth (fun v => s v + t * w v) :=
      fun x => (hs x).add (contDiffAt_const.mul (hw x))
    rw [← hj,operator_value A hg _ ((hj t).symm ▸ ht),mul_one]
    rfl
  · simp only [zero_mul,add_zero]
    linarith [congrArg (fun z => z * w u.val) he]

theorem growing (hε : Small ε) (hx : x ∈ Icc 0 R)
    (A : Scalar.Operator (f ε) (fun _ => 1) G) (y : ℝ) (u : Directions 2) :
    L G (base ε (x,y)) (base ε (x,y)) u = 2 * Hp ε x y u := by
  let s := base ε (x,y)
  have hs := base_smooth ε (x,y)
  have hr : HasDerivAt (fun t : ℝ => Newton.density 2 (fun v => s v + t * s v) u)
      (2 * g ε u) 0 := by
    have hu := ((((hasDerivAt_id' (0:ℝ)).const_add 1).pow 2).mul_const (g ε u))
    refine (hu.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).congr_deriv (by norm_num)
    rw [show (fun v => s v + t * s v) = (fun v => (1+t)*s v) by funext v; ring,
      Newton.density_smul _ hs,base_density]
    rfl
  have he : f ε u * Newton.density 2 s u = 1 := by
    rw [base_density,f_apply hε,one_div,inv_mul_cancel₀ (g_pos hε u).ne']
  rw [linearize A hs hs u (base_inside hε hx _ _) he hr, base_value,f_apply hε]
  have hh := (g_pos hε u).ne'
  field_simp

theorem translation (hε : Small ε) (hx : x ∈ Icc 0 R)
    (A : Scalar.Operator (f ε) (fun _ => 1) G) (y : ℝ) (a : Ambient 2) (u : Directions 2) :
    L G (base ε (x,y)) (fun v => ⟪a,v⟫) u = 0 := by
  let s := base ε (x,y)
  have hs := base_smooth ε (x,y)
  have hr : HasDerivAt (fun t : ℝ => Newton.density 2 (fun v => s v + t * ⟪a,v⟫) u) 0 0 := by
    apply (hasDerivAt_const (0:ℝ) (Newton.density 2 s u)).congr_of_eventuallyEq
    refine Eventually.of_forall fun t => ?_
    simpa only [real_inner_smul_left] using Newton.density_add_linear 2 hs (t • a) u
  have he : f ε u * Newton.density 2 s u = 1 := by
    rw [base_density,f_apply hε,one_div,inv_mul_cancel₀ (g_pos hε u).ne']
  exact (linearize A hs (fun _ => contDiffAt_const.inner ℝ contDiffAt_id) u
    (base_inside hε hx _ _) he hr).trans (mul_zero _)

end Orlicz.Counter.Time
