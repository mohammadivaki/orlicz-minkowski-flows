import Orlicz.LocalMaximal
import Orlicz.LocalSmooth
import Orlicz.LocalPolar
import Orlicz.Initial
noncomputable section
open Set Filter Topology MeasureTheory ConvexBody
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
namespace Orlicz
variable {n : ℕ}
open ParabolicCurvature ParabolicCurvature.Analysis ParabolicCurvature.Evolution
namespace Scalar
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 650000

variable {f : Profile n} {ϕ : ℝ → ℝ} {P : Point n → ℝ}

variable {X : Path n} {M : Surface n}

/-- The continuation criterion expressed in polar coordinates. -/
theorem Maximal.control (H : Maximal P M X) (B : X.Controlled) (R : X.Regular) :
    Control P M.K.innerSupportFun := by
  obtain ⟨a,b,ha,hb,h⟩ := B
  obtain ⟨d,D,hd,hD,hr⟩ := R
  refine ⟨a,b,d,D,ha,hb,hd,hD,?_⟩
  intro T hT u hu F t ht x
  have S : Slab P M T u := ⟨hT,hu,F⟩
  have htD : t ∈ X.D := by rw [H.interval]; exact ⟨T,u,S,ht⟩
  have he := H.agreement S t ht
  have hh (y : Directions n) : u t y.val ∈ Icc a b := by
    rw [← he y]
    exact (h ⟨⟨t,htD⟩,y⟩).1
  refine ⟨hh x,?_,(X.M t).radii x,S.radii ht (N := X.M t) he x,(hr ⟨⟨t,htD⟩,x⟩).2⟩
  have ht' := Ico_subset_Icc_self ht
  obtain ⟨N,hN,hs⟩ := support_model (F.smooth ht') (fun y => (F.eqn t ht' y).1.2)
  rw [← hN,data_position]
  rw [← hN] at hh
  exact (first_order_flat hs ha (fun y => (hh y).2) x (hh x).1).2.2

theorem Maximal.smooth (H : Maximal P M X) (E : Operator f ϕ P) : X.SmoothTime :=
  smoothTime E H.slabs

theorem Maximal.long_time (H : Maximal P M X) (hn : 0 < n) (hf : Paper.Smooth f)
    (hp : ∀ u, 0 < f u) (A : Speed ϕ) (E : Operator f ϕ P) (B : X.Controlled) (R : X.Regular) :
    X.D = Ici 0 ∧ ∃ v, DualSupport.dual (v 0) = Analysis.normalize M.K.innerSupportFun ∧
      Global P (rootDomain n) (fun t => DualSupport.dual (v t)) ∧
      Global (polarSpeed f ϕ) (rootDomain n) v ∧ Nonempty (Bounds (rootDomain n) (Ici 0) v) := by
  have hs : DualSupport.Strict M.K.innerSupportFun :=
    ⟨(initial M).1,fun x => ((initial M).2 x).2⟩
  obtain ⟨v,hv,F,G,K⟩ := global hn hf hp A E hs (H.control B R)
  refine ⟨Subset.antisymm X.times ?_,v,hv,F,G,K⟩
  rw [H.interval]
  intro t ht
  have ht' := add_pos_of_nonneg_of_pos (show 0 ≤ t from ht) one_pos
  exact ⟨t+1,_,⟨ht',hv,F _ ht'⟩,ht,lt_add_one _⟩

end Scalar
end Orlicz
