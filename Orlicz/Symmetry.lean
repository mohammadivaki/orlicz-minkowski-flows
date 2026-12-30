import Orlicz.SymmetryEstimates
import Orlicz.SymmetryRatio
import ChristoffelMinkowski.LabelFlowUnique

/-! # Preservation of the orthogonal symmetries

We compare a solution with each of its rotations on a compact time
interval. The ratio satisfies a scalar differential inequality at its
spatial maximum. An exponential weight rules out a maximum greater than
one. The same argument for the inverse rotation yields equality.
-/

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace Orlicz

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 600000

variable {n : ℕ} {a b t T : ℝ} {f : Profile n} {ϕ : ℝ → ℝ}
    {X : Path n} {μ : Measure (Directions n)} {G : Symmetry n}
    {u : Directions n} {M : Surface n} {R : Ambient n ≃ₗᵢ[ℝ] Ambient n}

open Newton (sphereIso)

namespace Symmetry

theorem weighted_maximum {S : Type} [TopologicalSpace S] [CompactSpace S]
    {r : ℝ → S → ℝ} {C : ℝ}
    (hc : ContinuousOn r.uncurry (Icc 0 T ×ˢ univ))
    (h₀ : ∀ u, r 0 u ≤ 1) (hT : 0 ≤ T)
    (hd : ∀ t ∈ Icc 0 T, ∀ u, (∀ v, r t v ≤ r t u) → 1 < r t u →
      ∃ d : ℝ, HasDerivWithinAt (fun z => r z u) d (Icc 0 T) t ∧
        d ≤ C * (r t u-1)) (v : S) : r T v ≤ 1 := by
  let c := -(C+1)
  let K := Icc 0 T ×ˢ (univ : Set S)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_univ
  let q (p : ℝ × S) := Real.exp (c*p.1) * (r p.1 p.2 - 1)
  have he : Continuous (fun p : ℝ × S => Real.exp (c*p.1)) := by fun_prop
  have hq : ContinuousOn q K := he.continuousOn.mul (hc.sub continuousOn_const)
  have hv : (T,v) ∈ K := ⟨⟨hT,le_rfl⟩,trivial⟩
  obtain ⟨⟨t,u⟩,ht,hm⟩ := hK.exists_isMaxOn ⟨_,hv⟩ hq
  have bound (z : ℝ × S) (hz : z ∈ K) : q z ≤ q (t,u) := hm hz
  by_contra! h
  have hp' : 0 < q (T,v) := mul_pos (Real.exp_pos _) (sub_pos.mpr h)
  have hp : 0 < q (t,u) := hp'.trans_le (hm hv)
  have hr : 1 < r t u := sub_pos.mp (pos_of_mul_pos_right hp (Real.exp_pos _).le)
  have ht' : 0 < t := ht.1.1.lt_of_ne (by rintro rfl; exact (h₀ u).not_gt hr)
  have hs (w) : r t w ≤ r t u := by
    have hh := bound (t,w) ⟨ht.1,trivial⟩
    change Real.exp (c*t) * (r t w-1) ≤ Real.exp (c*t) * (r t u-1) at hh
    exact (sub_le_sub_iff_right 1).mp (le_of_mul_le_mul_left hh (Real.exp_pos _))
  obtain ⟨d,hder,hb⟩ := hd t ht.1 u hs hr
  have hw := (((hasDerivAt_id' t).const_mul c).exp.hasDerivWithinAt).mul
    (hder.sub_const 1)
  have hv' := LabelFlow.left_time_derivative (T:=T) ⟨ht',ht.1.2⟩ hw
    (fun z hz => bound (z,u) ⟨hz,trivial⟩)
  change 0 ≤ Real.exp (c*t) * (c*1) * (r t u-1) + Real.exp (c*t) * d at hv'
  rw [mul_one,mul_assoc,← mul_add] at hv'
  have hn := nonneg_of_mul_nonneg_right hv' (Real.exp_pos _)
  unfold c at hn
  linarith only [hn,hb,hr]

theorem compare (H : X.Evolution f ϕ) (A : Orlicz.Speed ϕ)
    (hp : ∀ u, 0 < f u) (hf : ∀ u, f (sphereIso R u) = f u)
    (hM : ∀ u, X.h 0 (sphereIso R u) = X.h 0 u)
    (hT : T ∈ X.D) (u : Directions n) :
    X.h T (sphereIso R u) ≤ X.h T u := by
  obtain ⟨L,hL,hl⟩ := lipschitz A H.smooth hT
  obtain ⟨B,hB⟩ := coefficient_bound H hT R
  have hc : ContinuousOn (ratio X R).uncurry (slab n T) :=
    (rotated_continuous H.smooth hT R).div (height_continuous H.smooth hT)
      (fun p _ => ((X.M p.1).pos p.2).ne')
  have h₀ (v) : ratio X R 0 v ≤ 1 := by
    rw [ratio,hM,div_self ((X.M 0).pos v).ne']
  have hD : Icc 0 T ⊆ X.D := X.interval.ordConnected.out X.start hT
  apply (div_le_one ((X.M T).pos u)).mp
  refine weighted_maximum (C:=B*L) hc h₀ (X.times hT) ?_ u
  intro t ht w hm hr
  obtain ⟨d,hd,hq⟩ := derivative H A hp hf (hD ht) hm hr hL (hl t ht) (hB t ht w)
  exact ⟨d,hd.mono hD,hq⟩

end Symmetry

/-- Both solutions have the same time-dependent normalization factor.
No condition on its value is needed for the comparison. -/
theorem Path.Evolution.invariant_of_positive (H : X.Evolution f ϕ)
    (hp : ∀ u, 0 < f u) (A : Orlicz.Speed ϕ)
    (hG : Approx.Orthogonal G) (hf : Invariant G f) (hM : Invariant G (X.h 0)) :
    ∀ t ∈ X.D, Invariant G (X.h t) := by
  intro t ht g hg u
  obtain ⟨R,rfl⟩ := hG g hg
  have hi {k : Directions n → ℝ} (hk : Invariant G k) (v : Directions n) :
      k (sphereIso R.symm v) = k v := by
    have he := hk _ hg (sphereIso R.symm v)
    rwa [show sphereIso R (sphereIso R.symm v) = v from
      Subtype.ext (R.apply_symm_apply _),eq_comm] at he
  refine le_antisymm (Symmetry.compare H A hp (hf _ hg) (hM _ hg) ht u) ?_
  have h := Symmetry.compare (R:=R.symm) H A hp (hi hf) (hi hM) ht (sphereIso R u)
  rwa [show sphereIso R.symm (sphereIso R u) = u from Subtype.ext (R.symm_apply_apply _)] at h

theorem Path.Evolution.invariant [IsFiniteMeasure μ] (H : X.Evolution f ϕ)
    (d : Datum f μ) (A : Orlicz.Speed ϕ) (_N : X.Normalized μ ϕ)
    (hG : Approx.Orthogonal G) (hf : Invariant G f) (hM : Invariant G (X.h 0)) :
    ∀ t ∈ X.D, Invariant G (X.h t) :=
  H.invariant_of_positive d.pos A hG hf hM

end Orlicz
