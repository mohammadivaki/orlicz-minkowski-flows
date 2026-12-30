import Orlicz.NormalizedMaximal
import Orlicz.NormalizedPaste
import Orlicz.NormalizedCompact
noncomputable section
open Set Filter Topology MeasureTheory ConvexBody
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
namespace Orlicz
variable {n : ℕ}
variable {ϕ Φ : ℝ → ℝ} {μ : Measure (Directions n)} {f : Profile n}

namespace Nonlocal
variable {M : Surface n} {Y Z : ℝ → Surface n} {T U a : ℝ}


open Continuation (JetBound tube)
variable {X : Path n}

/-- Uniform higher spatial derivative estimates under the support,
normalization and curvature bounds of §3. -/
def HigherEstimates (μ : Measure (Directions n)) (f : Profile n) (ϕ : ℝ → ℝ) : Prop :=
  ∀ (X : Path n), X.Normalized μ ϕ → X.SmoothTime →
    (∀ t ∈ X.D, ∀ u, HasDerivWithinAt (fun z => X.h z u) (X.v f ϕ t u) X.D t) →
    X.Controlled → X.Regular →
    ∀ m, JetBound (tube n) (fun t : X.D => (X.M t.val).K.innerSupportFun) m

theorem Maximal.extend (H : Maximal μ f ϕ M X) (B : Unique μ f ϕ)
    (ha : a ∈ X.D) (J : Slab μ f ϕ U Z) (h : Z 0 = X.M a) :
    a + U / 2 ∈ X.D := by
  rw [H.interval] at ha ⊢
  obtain ⟨T,Y,K,hY,ha⟩ := ha
  have he : (Y a).K = (Z 0).K := by rw [h,H.agree K hY a ha]
  obtain ⟨W,hW,h₀⟩ := K.paste J B ha he
  exact ⟨a + U,W,hW,h₀.trans hY,add_nonneg ha.1 (half_pos J.positive).le,
    add_lt_add_right (half_lt_self J.positive) a⟩

/-- If the maximal time were finite, a sequence of slices approaching it
would have a smooth limit. The uniform lifetime near that limit permits
a restart before the maximal time which extends the original flow. -/
theorem Maximal.global (H : Maximal μ f ϕ M X) (A : ShortTime μ f ϕ) (B : Unique μ f ϕ)
    (C : X.Controlled) (R : X.Regular)
    (hj : ∀ m, JetBound (tube n) (fun t : X.D => (X.M t.val).K.innerSupportFun) m) :
    X.D = Ici 0 := by
  have hu : ¬ BddAbove X.D := by
    intro hb
    obtain ⟨t,_,ht,hd⟩ := exists_seq_tendsto_sSup ⟨_,X.start⟩ hb
    obtain ⟨L,j,hj',hl⟩ := smooth_subseq C R hj (fun i => ⟨t i,hd i⟩)
    obtain ⟨U,hU,hf⟩ := A L (fun i => X.M (t (j i))) hl
    have hg : ∀ᶠ i in atTop, sSup X.D - U / 2 < t (j i) :=
      (ht.comp hj'.tendsto_atTop).eventually (lt_mem_nhds (sub_lt_self _ (half_pos hU)))
    obtain ⟨i,⟨Z,J,h⟩,hi⟩ := (hf.and_eventually hg).exists
    exact (not_le.mpr (sub_lt_iff_lt_add.mp hi)) (le_csSup hb (H.extend B (hd _) J h))
  refine Subset.antisymm X.times fun x hx => ?_
  obtain ⟨y,hy,hxy⟩ := not_bddAbove_iff.mp hu x
  exact X.interval.ordConnected.out X.start hy ⟨hx,hxy.le⟩

theorem Maximal.continuation (H : Maximal μ f ϕ M X) (A : ShortTime μ f ϕ)
    (B : Unique μ f ϕ) (E : HigherEstimates μ f ϕ) : X.Continuation := by
  intro C R
  have hj := E _ H.normal H.smooth H.equation C R
  have hd := H.global A B C R hj
  exact ⟨hd,precompact_of_jets C R hj hd⟩

end Nonlocal
end Orlicz
