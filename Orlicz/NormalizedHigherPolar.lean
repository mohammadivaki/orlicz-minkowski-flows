import Orlicz.LocalBounds
import Orlicz.LocalCompactJets
import Orlicz.PrincipalRadiusCoordinates

/-! # The polar of the normalized flow

The polar supports solve the concave scalar equation with the additional
term (η − 1)u. Positive lower and upper bounds for the principal radii
and the support functions place the polar jets in
a compact subset of the ellipticity domain.
-/

noncomputable section

open Set Filter Topology MeasureTheory ConvexBody
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open ParabolicCurvature ParabolicCurvature.Analysis ParabolicCurvature.Evolution

namespace Orlicz.Nonlocal

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000

open Scalar Christoffel.PolarFlow
open DualSupport (Strict ray dual)

variable {n : ℕ} {f : Profile n} {ϕ : ℝ → ℝ} {M : Surface n} {X : Path n}
    {P : Point n → ℝ} {T t : ℝ} {g : ℝ → Ambient n → ℝ}

theorem primal_strict (M : Surface n) : Strict M.K.innerSupportFun :=
  ⟨(initial M).1,fun x => ((initial M).2 x).2⟩

theorem twice_value (M : Surface n) (x : Directions n) :
    dual (dual M.K.innerSupportFun) x.val = M.h x := by
  rw [dual_dual (primal_strict M),Analysis.normalize,Continuation.direction_unit]
  rfl

theorem twice_data (M : Surface n) (x : Directions n) :
    data (dual (dual M.K.innerSupportFun)) x.val = data M.K.innerSupportFun x.val := by
  have H := primal_strict M
  rw [data_eq,data_eq,delta_congr (u:=x)
    ((H.dual_strict.dual_strict.smooth x).of_le (by simp))
    ((H.smooth x).of_le (by simp)) (twice_value M)]

theorem polar_compact (hn : 0 < n) (B : X.Controlled) (R : X.Regular) :
    ∃ K : Set (Point n), IsCompact K ∧ K ⊆ rootDomain n ∧
      ∀ t ∈ X.D, ∀ y : Directions n, data (dual (X.M t).K.innerSupportFun) y.val ∈ K := by
  obtain ⟨a,b,ha,hb,h⟩ := B
  obtain ⟨d,D,hd,hD,hr⟩ := R
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  let c := ((n:ℝ)*D)⁻¹
  let L := ((a/b)*(d*(a/b)^2))⁻¹
  have hc : 0 < c := by unfold c; positivity
  refine ⟨_,compactRegion_compact n b⁻¹ a⁻¹ c L,?_,?_⟩
  · intro z hz
    have hi := controlled_admissible (inv_pos.mpr hb) hc hz.2
    exact rootDomain_contains n z hi.1 hi.2.1
  intro t ht y
  let x := ray (dual (X.M t).K.innerSupportFun) y
  have H := primal_strict (X.M t)
  have hh (u : Directions n) : (X.M t).K.innerSupportFun u.val ∈ Icc a b :=
    (h (⟨t,ht⟩,u)).1
  refine compact H.dual_strict ha hb hd hD ?_ ?_ ?_ (hr (⟨t,ht⟩,x)).2
  · rw [twice_value]
    exact hh x
  · rw [twice_data]
    change ‖position (data (X.M t).K.innerSupportFun x.val)‖ ∈ Icc a b
    obtain ⟨N,hN,hs⟩ := H.model
    rw [← hN,data_position]
    rw [← hN] at hh
    exact (first_order_flat hs ha (fun y => (hh y).2) x (hh x).1).2.2
  · rw [twice_data]
    exact initial_radii (X.M t) x

theorem velocity_primal (E : Operator f ϕ P) (M : Surface n) (x : Directions n) (η : ℝ) :
    velocity f ϕ M η x = P (data M.K.innerSupportFun x.val) + (1-η)*M.h x := by
  rw [E.value _ ((initial M).2 x) _ (initial_radii M x) (unit_norm x)]
  change velocity f ϕ M η x =
    Paper.radial f x.val * M.h x * ϕ (M.h x) * pk n (M.radii x) - M.h x + _
  rw [Paper.radial_val,M.density x,velocity]
  ring

theorem velocity_polar (hn : 0 < n) (hf : Paper.Smooth f) (hp : ∀ u, 0 < f u)
    (E : Operator f ϕ P) (M : Surface n) (x : Directions n) (η : ℝ) :
    let y := ray M.K.innerSupportFun x
    let u := dual M.K.innerSupportFun;
    -(u y.val / M.h x) * velocity f ϕ M η x =
      polarSpeed f ϕ (data u y.val) + (η - 1) * u y.val := by
  intro y u
  have H := primal_strict M
  have he := speed_relation hn hf hp E H.dual_strict (DualSupport.radial _) y
  have hy : ray u y = x := H.reverse x
  change P (data (dual u) (ray u y).val) =
    -(dual u (ray u y).val / u y.val) * polarSpeed f ϕ (data u y.val) at he
  rw [hy,twice_data,twice_value] at he
  have hx := M.pos x
  have hv : 0 < u y.val := H.dual_strict.pos y
  rw [velocity_primal E,he]
  field_simp
  ring

/-- On each closed subinterval the homogeneous support has a joint smooth extension. -/
theorem extension (H : X.SmoothTime) (ht : t ∈ X.D) :
    ∃ T : ℝ, t < T ∧ Ico 0 T ⊆ X.D ∧ ∃ g : ℝ → Ambient n → ℝ,
      (∀ r ∈ Ico 0 T, g r = (X.M r).K.innerSupportFun) ∧ SmoothAlong g (Ico 0 T) := by
  obtain ⟨T,htT,hD,g,hg,hs⟩ := H t ht
  exact ⟨T,htT,hD,g,fun r hr => (hg r hr).trans (X.M r).extend_support,hs⟩

theorem polar_derivative (hn : 0 < n) (hf : Paper.Smooth f) (hp : ∀ u, 0 < f u)
    (E : Operator f ϕ P)
    (he : ∀ t ∈ X.D, ∀ u, HasDerivWithinAt (fun z => X.h z u) (X.v f ϕ t u) X.D t)
    (hD : Ico 0 T ⊆ X.D) (hg : ∀ r ∈ Ico 0 T, g r = (X.M r).K.innerSupportFun)
    (hs : SmoothAlong g (Ico 0 T)) (ht : t ∈ Ioo 0 T) (y : Directions n) :
    HasDerivAt (fun s => dual (g s) y.val)
      (polarSpeed f ϕ (data (dual (g t)) y.val) + (X.η t - 1) * dual (g t) y.val) t := by
  have hj (r : ℝ) (hr : r ∈ Ico 0 T) : Strict (g r) := hg r hr ▸ primal_strict (X.M r)
  have ht' := Ioo_subset_Ico_self ht
  have hu := Ico_mem_nhds ht.1 ht.2
  obtain ⟨x,rfl⟩ := (hj _ ht').bijective.2 y
  have hd : HasDerivWithinAt (fun s => g s x.val) (X.v f ϕ t x) (Ico 0 T) t := by
    refine ((he t (hD ht') x).mono hD).congr (fun s hs => ?_) ?_
    · rw [hg s hs]; rfl
    · rw [hg t ht']; rfl
  have h := (DualSupport.time_derivative hs hj ht' (uniqueDiffWithinAt_of_mem_nhds hu) x hd).hasDerivAt hu
  rw [hg t ht'] at h ⊢
  exact (velocity_polar hn hf hp E (X.M t) x (X.η t)) ▸ h

end Orlicz.Nonlocal
