import Orlicz.CounterTimeResponse

/-! # The spatial jet norm and the homogeneous evolution -/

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


abbrev Space (n : ℕ) (α : ℝ≥0) := HolderSpace α (Directions n) (Point n)

def Represents (b : Space n α) (w : Ambient n → ℝ) : Prop :=
  (∀ u : Directions n, ContDiffAt ℝ 2 w u.val) ∧ ∀ u, b u = delta w u.val

theorem space_lip :
    LipschitzWith 1 (fun p : Cyl (Directions n) T => p.val.space) := by
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro p q
  rw [NNReal.coe_one,one_mul,slab_dist]
  exact le_add_of_nonneg_right (Real.sqrt_nonneg _)

theorem slice_lip (t : Icc (0:ℝ) T) :
    LipschitzWith 1 (fun u : Directions n => slabMk u t) := by
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro p q
  simp [slab_dist]

def Static : Space n α →L[ℝ] Jets n α T :=
  HolderSpace.compLipschitzL _ space_lip

def trace (t : Icc (0:ℝ) T) : Jets n α T →L[ℝ] Space n α :=
  HolderSpace.compLipschitzL _ (slice_lip t)

@[simp] theorem Static_apply (b : Space n α) (p : Cyl (Directions n) T) :
    Static b p = b p.val.space := rfl

@[simp] theorem trace_apply (t : Icc (0:ℝ) T) (b : Jets n α T) (u : Directions n) :
    trace t b u = b (slabMk u t) := rfl

theorem norm_Static : ‖Static (T:=T) (n:=n) (α:=α)‖ ≤ 1 :=
  HolderSpace.norm_compLipschitzL_le_one _

theorem norm_trace (t : Icc (0:ℝ) T) : ‖trace (n:=n) (α:=α) t‖ ≤ 1 :=
  HolderSpace.norm_compLipschitzL_le_one _

theorem smooth_rep {w : Ambient n → ℝ} (hα : 0 < α) (hα₁ : α ≤ 1)
    (hw : Newton.Smooth w) : ∃ b : Space n α, Represents b w := by
  obtain ⟨_,_,hh⟩ := static_smooth hα hα₁ (delta_cd hw)
  obtain ⟨b,hb,_⟩ := hh 0
  refine ⟨trace ⟨0,le_rfl,le_rfl⟩ b,fun u => (hw u).of_le (by simp),fun u => ?_⟩
  rw [trace_apply,hb,space_slabMk]

variable {W : Solver n α T} {B : Rates n α T} {D : Ambient n → Rate n}

/-- Linearly evolving a time-independent jet, with a possible inhomogeneous term. -/
theorem evolve {b : Space n α} {w : Ambient n → ℝ} (hb : Represents b w)
    (hW : LinearSolves D W) (hB : Acts D B) (F : Round n α T) :
    ∃ u : ℝ → Ambient n → ℝ, u 0 = w ∧ ∀ t : Icc (0:ℝ) T,
      Represents (trace t (linear B W (Static b) + W F)) (u t) ∧
      ∀ x : Directions n, HasDerivWithinAt (fun r => u r x.val)
        (D x.val (delta (u t) x.val) + F (slabMk x t)) (Icc 0 T) t := by
  obtain ⟨v,h0,hv,hv'⟩ := hW.solve (B (Static b) + F)
  refine ⟨fun t x => w x + v t x,by simp [h0],?_⟩
  intro t
  refine ⟨⟨fun x => (hb.1 x).add (hv t).contDiffAt,fun x => ?_⟩,fun x => ?_⟩
  · rw [linear_apply,add_assoc,← map_add,trace_apply,HolderSpace.add_apply,Static_apply,
      space_slabMk,hb.2,(hv' x t).1,delta_add (hb.1 x) (hv t).contDiffAt]
  · apply ((hv' x t).2.const_add (w x.val)).congr_deriv
    rw [HolderSpace.add_apply,hB,space_slabMk,Static_apply,space_slabMk,hb.2,
      delta_add (hb.1 x) (hv t).contDiffAt,map_add]
    ring

theorem homogeneous {b : Space n α} {w : Ambient n → ℝ} (hb : Represents b w)
    (hW : LinearSolves D W) (hB : Acts D B) :
    ∃ u : ℝ → Ambient n → ℝ, u 0 = w ∧ ∀ t : Icc (0:ℝ) T,
      Represents (trace t (linear B W (Static b))) (u t) ∧
      ∀ x : Directions n, HasDerivWithinAt (fun r => u r x.val)
        (D x.val (delta (u t) x.val)) (Icc 0 T) t := by
  simpa using evolve hb hW hB 0

end Orlicz.Counter.Time
