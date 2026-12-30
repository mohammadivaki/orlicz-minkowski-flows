import Orlicz.ForcedScaling
import Orlicz.ForcedUniform
import Orlicz.ForcedOperator
import Orlicz.ForcedMixed
import Orlicz.NormalizedShort

/-! # The short-time solution of (2.1)

For a prescribed continuous coefficient η choose q(0) = 0 and
q′ = 1 − η. Substitution of h = exp(q)u reduces the problem to a
parabolic equation with a time-dependent parameter q. The lifetime
and the bounds for the supports and their area densities are uniform
for nearby initial data. The contraction in the coefficient η then
yields the nonlocal solution.
-/
noncomputable section
open Set Filter Topology MeasureTheory ConvexBody
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
namespace Orlicz
variable {n : ℕ}
variable {ϕ Φ : ℝ → ℝ} {μ : Measure (Directions n)} {f : Profile n}


namespace Forced

theorem local_solvability (hn : 0 < n) (hf : Paper.Smooth f) (hp : ∀ u, 0 < f u)
    (A : Orlicz.Speed ϕ) : Nonlocal.LocalSolvability f ϕ := by
  intro M Y h
  obtain ⟨G,U,a,b,ha,hb,ho,hg,hi,he,hE⟩ := operator_exists hn hf hp A M
  have E : Formula G U f ϕ a b := hE
  refine ⟨a,b,ha,hb,?_⟩
  intro B hB
  obtain ⟨τ,hτ,ht⟩ := common_time (α:=1/2) (by norm_num) (by norm_num) ho hg h hi he hB
  refine ⟨τ,hτ,ht.frequently.mono fun i hi' T hT η hη => ?_⟩
  obtain ⟨D,S,h₀,hq,hq'⟩ := hi' T hT η hη
  obtain ⟨H⟩ := S.evolution
  obtain ⟨Z,hZ,hv⟩ := H.models E h₀ hq
  have he := H.rescale E hv hq'
  exact ⟨Z,⟨hT.1,H.spatial_regular hq' Z (fun t x => (hv t x).1),
    fun t ht x => (he ⟨t,ht⟩ x).2⟩,fun t ht x => (he ⟨t,ht⟩ x).1,hZ⟩

end Forced

theorem Nonlocal.short [IsFiniteMeasure μ] (hn : 0 < n) (d : Datum f μ) (A : Speed ϕ) :
    Nonlocal.ShortTime μ f ϕ :=
  Nonlocal.short_time d A (Forced.local_solvability hn d.smooth d.pos A)

end Orlicz
