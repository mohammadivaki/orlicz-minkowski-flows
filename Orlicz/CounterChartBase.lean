import Orlicz.CounterTimeSpace
import Orlicz.CounterTimeOperator
import Orlicz.CounterVolGram
import Orlicz.CounterTimeStep
import Orlicz.CounterCapsEquator

/-! # The translated supports and their derivatives in the spatial Hölder norm -/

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

namespace Represents

theorem add {c : Space 2 α} {v : Ambient 2 → ℝ} (hb : Represents b w)
    (hc : Represents c v) : Represents (b+c) (fun u => w u + v u) := by
  refine ⟨fun u => (hb.1 u).add (hc.1 u),fun u => ?_⟩
  rw [HolderSpace.add_apply,hb.2,hc.2,delta_add (hb.1 u) (hc.1 u)]

theorem smul (hb : Represents b w) (a : ℝ) : Represents (a • b) (fun u => a*w u) := by
  refine ⟨fun u => contDiffAt_const.mul (hb.1 u),fun u => ?_⟩
  rw [HolderSpace.smul_apply,hb.2,delta_smul (hb.1 u)]

theorem sub {c : Space 2 α} {v : Ambient 2 → ℝ} (hb : Represents b w)
    (hc : Represents c v) : Represents (b-c) (fun u => w u - v u) := by
  simpa only [neg_one_smul,neg_one_mul,sub_eq_add_neg] using hb.add (hc.smul (-1))

end Represents

namespace Chart

def value (α : ℝ≥0) : Space 2 α →L[ℝ] Profile 2 :=
  let L : Space 2 α →ₗ[ℝ] Profile 2 := {
    toFun := fun Y => ⟨fun u => (Y u).1.2.1, Y.continuous.fst.snd.fst⟩
    map_add' := by intros; ext; rfl
    map_smul' := by intros; ext; rfl }
  L.mkContinuous 1 fun Y => by
    rw [one_mul]
    apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro t
    have hh := Y.norm_apply_le t
    rw [Prod.norm_def,Prod.norm_def,Prod.norm_def] at hh
    exact (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hh))

theorem value_apply (b : Space 2 α) (u : Directions 2) : value α b u = (b u).1.2.1 := rfl

theorem value_rep (hb : Represents b w) (u : Directions 2) : value α b u = w u.val := by
  rw [value_apply,hb.2]
  rfl

open Classical in
def jetOf (α : ℝ≥0) (w : Ambient 2 → ℝ) : Space 2 α :=
  if h : ∃ b : Space 2 α, Represents b w then h.choose else 0

theorem jetOf_rep (ha : 0 < α) (ha' : α ≤ 1) (hw : Newton.Smooth w) :
    Represents (jetOf α w) w := by
  have hh := smooth_rep ha ha' hw
  rw [jetOf,dite_eq_left hh]
  exact hh.choose_spec

def axis (α : ℝ≥0) (i : Fin 3) : Space 2 α := jetOf α (fun u => u i)

theorem axis_rep (ha : 0 < α) (ha' : α ≤ 1) (i : Fin 3) :
    Represents (axis α i) (fun u => u i) :=
  jetOf_rep ha ha' fun _ => (show ContDiff ℝ ∞ (fun u : Ambient 2 => u i) by fun_prop).contDiffAt

def dir (α : ℝ≥0) (p : ℝ × ℝ) (i : Fin 2) : Space 2 α :=
  ![Real.cos p.2 • axis α 0 + Real.sin p.2 • axis α 1,
    (R+p.1) • (-Real.sin p.2 • axis α 0 + Real.cos p.2 • axis α 1)] i

def lift (α : ℝ≥0) (ε : ℝ) (p : ℝ × ℝ) : Space 2 α :=
  jetOf α (fun _ => 1) + ε • jetOf α cubic + (R+p.1) • dir α p 0

theorem dir_rep (ha : 0 < α) (ha' : α ≤ 1) (p : ℝ × ℝ) (i : Fin 2) :
    Represents (dir α p i) (fun u => ⟪basis p i,u⟫) := by
  have h₀ := axis_rep ha ha' 0
  have h₁ := axis_rep ha ha' 1
  fin_cases i
  · change Represents (dir α p 0) (fun u => ⟪basis p 0,u⟫)
    simp_rw [basis_inner_zero]
    exact (h₀.smul _).add (h₁.smul _)
  · change Represents (dir α p 1) (fun u => ⟪basis p 1,u⟫)
    simp_rw [basis_inner_one]
    exact ((h₀.smul _).add (h₁.smul _)).smul _

theorem lift_rep (ha : 0 < α) (ha' : α ≤ 1) (ε : ℝ) (p : ℝ × ℝ) :
    Represents (lift α ε p) (base ε p) := by
  have h₀ := jetOf_rep ha ha' Newton.smooth_one
  have h₁ := jetOf_rep ha ha' (show Newton.Smooth cubic from fun _ => cubic_smooth.contDiffAt)
  unfold base
  simp_rw [real_inner_smul_left]
  exact (h₀.add (h₁.smul _)).add ((dir_rep ha ha' p 0).smul _)

theorem value_lift (ha : 0 < α) (ha' : α ≤ 1) (ε : ℝ) (p : ℝ × ℝ) :
    value α (lift α ε p) = Hp ε p.1 p.2 :=
  ContinuousMap.ext (value_rep (lift_rep ha ha' _ _))

theorem dir_smooth (α : ℝ≥0) (i : Fin 2) : ContDiff ℝ ∞ (fun p => dir α p i) := by
  fin_cases i
  · exact (contDiff_snd.cos.smul contDiff_const).add (contDiff_snd.sin.smul contDiff_const)
  · exact (contDiff_const.add contDiff_fst).smul
      ((contDiff_snd.sin.neg.smul contDiff_const).add (contDiff_snd.cos.smul contDiff_const))

theorem lift_smooth (α : ℝ≥0) :
    ContDiff ℝ ∞ (fun z : ℝ × ℝ × ℝ => lift α z.1 z.2) :=
  (contDiff_const.add (contDiff_fst.smul contDiff_const)).add
    ((contDiff_const.add contDiff_snd.fst).smul ((dir_smooth α 0).comp contDiff_snd))

theorem lift_p_smooth (α : ℝ≥0) (ε : ℝ) : ContDiff ℝ ∞ (lift α ε) :=
  (lift_smooth α).comp (f := fun p => (ε,p)) (contDiff_const.prodMk contDiff_id)

end Chart

end Orlicz.Counter.Time
