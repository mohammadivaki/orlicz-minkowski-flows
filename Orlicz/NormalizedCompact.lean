import Orlicz.LocalCompact

/-! # Smooth compactness on the maximal interval

The derivative bounds for the supports yield a smooth subsequence along
any sequence of times in the maximal interval. In particular the result
applies along sequences tending to a finite endpoint. The lower bounds
for the supports and the radii ensure that the limit is admissible.
-/

noncomputable section

open Set Filter Topology ConvexBody
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open Continuation (JetBound tube)

namespace Orlicz.Nonlocal

variable {n : ℕ} {X : Path n}

/-- Hausdorff convergence, smooth convergence and convergence of the area
densities along a common subsequence. -/
theorem converges_subseq (B : X.Controlled) (R : X.Regular)
    (hj : ∀ m, JetBound (tube n) (fun t : X.D => (X.M t.val).K.innerSupportFun) m)
    (t : ℕ → X.D) : ∃ L, ∃ j : ℕ → ℕ, StrictMono j ∧
      X.Converges atTop (fun i => (t (j i)).val) L := by
  obtain ⟨a,b,ha,hb,h⟩ := B
  obtain ⟨c,d,hc,_,hr⟩ := R
  let Y := fun i => X.M (t i).val
  have hf (i : ℕ) : (Y i).K ∈ Family n 0 b :=
    ⟨fun x => ⟨((Y i).pos x).le,(h (t i,x)).1.2⟩,
      fun x => add_nonneg ((Y i).pos x).le ((Y i).pos (opposite x)).le⟩
  obtain ⟨K,_,j,hj',hk⟩ := (compact_family hb.le).tendsto_subseq hf
  let S := Y ∘ j
  have hS (m : ℕ) : JetBound (tube n) (fun i => (S i).K.innerSupportFun) m := by
    refine ⟨fun i => (hj m).smooth (t (j i)),fun l hl => ?_⟩
    obtain ⟨C,hC⟩ := (hj m).bound l hl
    exact ⟨C,fun i => hC (t (j i))⟩
  obtain ⟨hs,hlim⟩ := Scalar.supports_limit (S:=S) hk hS
  have hi := Scalar.strict_limit (S:=S) ha hc
    (fun i x => (h (t (j i),x)).1.1) (fun i x l => ((hr (t (j i),x)).2 l).1) hs hlim
  obtain ⟨L,hL⟩ := Scalar.model hs hi
  have he : L.K = K := eq_iff_forall_innerSupportFun_sphere_eq.mpr fun x => (hL x).1
  subst K
  have hm : SmoothLimit atTop S L := hlim
  exact ⟨L,j,hj',hm,hk,Scalar.density_limit hm⟩

theorem smooth_subseq (B : X.Controlled) (R : X.Regular)
    (hj : ∀ m, JetBound (tube n) (fun t : X.D => (X.M t.val).K.innerSupportFun) m)
    (t : ℕ → X.D) : ∃ L, ∃ j : ℕ → ℕ, StrictMono j ∧
      SmoothLimit atTop (fun i => X.M (t (j i)).val) L := by
  obtain ⟨L,j,hj',h⟩ := converges_subseq B R hj t
  exact ⟨L,j,hj',h.1⟩

theorem precompact_of_jets (B : X.Controlled) (R : X.Regular)
    (hj : ∀ m, JetBound (tube n) (fun t : X.D => (X.M t.val).K.innerSupportFun) m)
    (hD : X.D = Ici 0) : X.Precompact := by
  apply Scalar.precompact_of_jets hD _ R B
  rw [hD] at hj
  exact hj

end Orlicz.Nonlocal
