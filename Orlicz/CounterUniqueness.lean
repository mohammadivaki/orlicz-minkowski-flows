import Orlicz.CounterGeometric
import Orlicz.CounterClassical

/-! # Uniqueness of the support for the local geometric flow -/

noncomputable section

open Set
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace Orlicz.Counter

theorem same_support {X Y : Path 2} {f : Profile 2} {ϕ : ℝ → ℝ}
    (hf : Paper.Smooth f) (hp : ∀ u, 0 < f u) (P : Speed ϕ)
    (hX : X.Local) (dX : X.D = Ici 0) (WX : X.GeometricFlow f ϕ)
    (hY : Y.Local) (dY : Y.D = Ici 0) (WY : Y.GeometricFlow f ϕ)
    (hi : Y.h 0 = X.h 0) : ∀ t : ℝ, 0 ≤ t → Y.h t = X.h t := by
  obtain ⟨G,A⟩ := Scalar.operator_exists (by decide : 0 < 2) hf hp P
  obtain ⟨sX,eX⟩ := geometric_scalar dX hX WX
  obtain ⟨sY,eY⟩ := geometric_scalar dY hY WY
  intro t ht
  rcases ht.eq_or_lt with h|h
  · exact h ▸ hi
  have HX := Time.classical A dX hX sX eX (s:=0) le_rfl h
  have HY := Time.classical A dY hY sY eY (s:=0) le_rfl h
  have h₀ (x : Directions 2) : Time.shiftedSupport Y 0 0 x.val = Time.shiftedSupport X 0 0 x.val := by
    change Y.h (0+0) x = X.h (0+0) x
    rw [add_zero,hi]
  apply ContinuousMap.ext
  intro x
  have he : Y.h (0+t) x = X.h (0+t) x := HY.unique HX A h₀ ⟨t,ht,le_rfl⟩ x
  rwa [zero_add] at he

end Orlicz.Counter
