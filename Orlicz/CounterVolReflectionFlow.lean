import Orlicz.CounterVolReflectionJet

/-! # Preservation of the reflection symmetry on a closed time interval

We use comparison for two classical solutions. At each normal the
segment joining their two jets stays in the strictly convex domain.
This version of the argument of ParabolicCurvature.Analysis.Bridge
requires only two spatial derivatives.
-/

noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff NNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical ChristoffelMinkowski.Short
open TauCeti TauCeti.ParabolicSpaceTime
open ParabolicCurvature ParabolicCurvature.Analysis ParabolicCurvature.Evolution

namespace Orlicz.Counter

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000

attribute [local instance] derivativesGroup derivativesSpace bilinearGroup bilinearSpace
  dualGroup dualSpace derivativesFinite

namespace Time

variable {α : ℝ≥0} {T ε : ℝ} {p : ℝ × ℝ} {b : Space 2 α} {w : Ambient 2 → ℝ}


variable {G : Point 2 → ℝ} {ϕ : ℝ → ℝ} {u v : ℝ → Ambient 2 → ℝ}

structure ClassicalSolution (T : ℝ) (G : Point 2 → ℝ) (u : ℝ → Ambient 2 → ℝ) : Prop where
  spatial : ∀ t : Icc (0:ℝ) T, ∀ x : Directions 2, ContDiffAt ℝ 2 (u t) x.val
  joint : Continuous (fun q : Icc (0:ℝ) T × Directions 2 => data (u q.1) q.2.val)
  inside : ∀ t : Icc (0:ℝ) T, ∀ x : Directions 2, data (u t) x.val ∈ rootDomain 2
  equation : ∀ t : Icc (0:ℝ) T, ∀ x : Directions 2,
    HasDerivWithinAt (fun r => u r x.val) (G (data (u t) x.val)) (Icc 0 T) t

theorem ClassicalSolution.unique {f : Profile 2} (F : ClassicalSolution T G u)
    (H : ClassicalSolution T G v) (A : Scalar.Operator f ϕ G)
    (h : ∀ x : Directions 2, u 0 x.val = v 0 x.val)
    (t : Icc (0:ℝ) T) (x : Directions 2) : u t x.val = v t x.val := by
  have hc : Continuous (fun q : Icc (0:ℝ) T × Icc (0:ℝ) 1 × Directions 2 => (q.1,q.2.2)) :=
    continuous_fst.prodMk continuous_snd.snd
  have hh : Continuous (fun q : Icc (0:ℝ) T × Icc (0:ℝ) 1 × Directions 2 =>
      betweenData (u q.1) (v q.1) q.2.1 q.2.2.val) :=
    ((continuous_subtypeVal.comp continuous_snd.fst).smul
      ((F.joint.comp hc).sub (H.joint.comp hc))).add (H.joint.comp hc)
  have hl (r : Icc (0:ℝ) T) := linked (F.inside r) (H.inside r)
  obtain ⟨C,hC⟩ := Analysis.Flow.potential (rootDomain_open 2) A.smooth hh
    (fun q => hl q.1 q.2.1 q.2.1.prop q.2.2) (continuous_subtypeVal.comp continuous_snd.snd)
  let w := fun r y => u r y - v r y
  have hw : Continuous (fun q : Directions 2 × Icc (0:ℝ) T => w q.2 q.1.val) :=
    ((F.joint.comp continuous_swap).fst.snd.fst).sub
      (H.joint.comp continuous_swap).fst.snd.fst
  have he (a : ℝ) : a * (u t x.val - v t x.val) ≤ 0 := by
    refine signed_maximum (u:=w) (a:=a) (C:=C) hw
      (fun z => by simp [w,h z]) ?_ t x
    intro r hr y hp hm
    let s : Icc (0:ℝ) T := ⟨r,Ioc_subset_Icc_self hr⟩
    refine ⟨_,(F.equation s y).sub (H.equation s y),?_⟩
    exact between_max (a:=a) (x:=y) (rootDomain_open 2) A.smooth A.elliptic (hl s)
      (F.spatial s y) (H.spatial s y) (fun c hc => hC (s,⟨c,hc⟩,y)) hp hm
  linarith [he 1,he (-1)]

theorem ClassicalSolution.reflected (F : ClassicalSolution T G u)
    (hε : Small ε) (A : Scalar.Operator (f ε) ϕ G) :
    ClassicalSolution T G (fun t => u t ∘ flipLinear) := by
  refine ⟨fun t x => (F.spatial t (flip x)).comp x.val
    (matrixOf flipLinear).contDiff.contDiffAt,?_,
    fun t x => flip_inside (F.inside t (flip x)),fun t x => ?_⟩
  · have hc : Continuous (fun q : Icc (0:ℝ) T × Directions 2 => (q.1,flip q.2)) :=
      continuous_fst.prodMk (flip.continuous.comp continuous_snd)
    have hd : Continuous (fun q : Icc (0:ℝ) T × Directions 2 =>
        delta (u q.1) (flip q.2).val) := by
      have hh := F.joint.comp hc
      simp only [Function.comp_def,data_eq] at hh
      have hk : Continuous (fun q : Icc (0:ℝ) T × Directions 2 =>
          ((((flip q.2).val,0,0),0) : Point 2)) := by fun_prop
      exact (hh.sub hk).congr fun q => add_sub_cancel_left _ _
    simp_rw [data_eq,← action_delta]
    have hk : Continuous (fun q : Icc (0:ℝ) T × Directions 2 =>
        (((q.2.val,0,0),0) : Point 2)) := by fun_prop
    exact hk.add ((action flipLinear).continuous.comp hd)
  · rw [flip_twice hε A (F.spatial t) (F.inside t (flip x))]
    exact F.equation t (flip x)

theorem Symmetric.flow (hs : Symmetric fun x => u 0 x.val) (hε : Small ε)
    (A : Scalar.Operator (f ε) ϕ G) (Y : Jets 2 α T) (hi : ∀ p, Y p ∈ rootDomain 2)
    (hc : ∀ t : Icc (0:ℝ) T, ∀ x : Directions 2, ContDiffAt ℝ 2 (u t) x.val)
    (he : ∀ x : Directions 2, ∀ t : Icc (0:ℝ) T,
      Y (slabMk x t) = data (u t) x.val ∧
      HasDerivWithinAt (fun r => u r x.val) (G (data (u t) x.val)) (Icc 0 T) t)
    (t : Icc (0:ℝ) T) : Symmetric fun x => u t x.val := by
  have F : ClassicalSolution T G u := by
    refine ⟨hc,?_,fun t x => (he x t).1 ▸ hi (slabMk x t),fun t x => (he x t).2⟩
    exact ((Y.continuous.comp continuous_slabMk).comp continuous_swap).congr
      (fun q => (he q.2 q.1).1)
  exact (F.reflected hε A).unique F A hs t

end Time

end Orlicz.Counter
