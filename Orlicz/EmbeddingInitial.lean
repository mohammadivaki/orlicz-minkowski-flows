import Orlicz.EmbeddingSupport
import Orlicz.EmbeddingLabels

/-! # The initial parametrization

We use the change of labels of ChristoffelMinkowski.LabelFlowParameters.
The initial support determines the point with prescribed normal, and the
immersion hypothesis yields injectivity of the differential on the tangent
space.
-/

noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace Orlicz

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 650000

variable {n : ℕ} {X : Path n} {f : Profile n} {ϕ : ℝ → ℝ} {a t : ℝ}

open LabelFlow Continuation

namespace Lift

variable {M : Surface n} {Z : C(Directions n, Ambient n)} {ν : Directions n → Directions n}

theorem point_eq (ho : Embedding.Outward Z ν) (he : Embedding.support Z = M.h)
    (y : Directions n) : Z y = (model M).embedding (ν y) := by
  let _ := directions_nonempty n
  apply (model M).eq_gauss ((model M).body_support (strict M))
  · intro u
    change ⟪Z y,u.val⟫ ≤ M.h u
    rw [← he]
    exact (Embedding.support_max Z u).2 (mem_range_self y)
  · change ⟪Z y,(ν y).val⟫ = M.h (ν y)
    rw [← he,Embedding.contact_value (ho.supporting y)]

theorem initial_labels (ho : Embedding.Outward Z ν) (hi : Function.Injective Z)
    (hs : Immersed Z) (he : Embedding.support Z = M.h) :
    Labels (fun w => (ν (directionOf w)).val) ν := by
  let B := model M
  let W : Slice n := ⟨Z,0,ν,0,0⟩
  have he' (y) : W.X y - 0 = B.embedding (W.ν y) := by
    rw [sub_zero]
    exact point_eq ho he y
  let f := fun w => (ν (directionOf w)).val
  have hf (y : Directions n) : f y.val = (ν y).val := by simp [f,direction_unit]
  have hc : ∀ y : Directions n, ContDiffAt ℝ ∞ f y.val :=
    initial_smooth (Z:=W) (strict M) hs he'
  refine ⟨hf,initial_bijective (Z:=W) ho hi he',hc,?_⟩
  intro y
  have hg : ContDiffAt ℝ ∞ B.gauss (f y.val) := by
    rw [hf]
    exact B.gauss_smooth _
  have hx (u : Directions n) : (B.gauss ∘ f) u.val = Z u := by
    rw [Function.comp_apply,hf,point_eq ho he]
    rfl
  have hinj := tangent_immersion hs hx y (hg.comp y.val (hc y))
  rw [fderiv_comp _ (hg.differentiableAt (by simp)) ((hc y).differentiableAt (by simp))] at hinj
  intro v hv w hw h
  exact hinj hv hw (congrArg (fderiv ℝ B.gauss (f y.val)) h)

end Lift

end Orlicz
