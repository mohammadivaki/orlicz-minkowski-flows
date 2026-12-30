import Orlicz.NormalizedSlab
import Orlicz.Symmetry

/-! # The conserved integral in the normalized equation

For uniqueness we use a primitive of 1/ϕ on the positive half-line.
Its integral has the same value for both solutions at every common time.
Thus each quotient of the supports takes a value at least one.
-/

noncomputable section

open Set Filter Topology MeasureTheory ConvexBody
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace Orlicz.Nonlocal

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 650000

variable {n : ℕ} {a b t T U : ℝ} {μ : Measure (Directions n)} {f : Profile n}
  {ϕ Φ : ℝ → ℝ} {Y Z : ℝ → Surface n} {u v : Directions n}

namespace Slab

def solutionPath (H : Slab μ f ϕ T Y) : Path n where
  D := Ico 0 T
  start := ⟨le_rfl,H.positive⟩
  times := fun _ h => h.1
  interval := convex_Ico _ _
  M := Y
  η := fun t => zeta μ ϕ (Y t)

theorem solutionSmooth (H : Slab μ f ϕ T Y) : H.solutionPath.SmoothTime :=
  fun _ ht => ⟨T,ht.2,Subset.rfl,H.smooth⟩

private theorem primitive (P : Speed ϕ) : ∃ Φ, Primitive ϕ Φ 1 := by
  refine ⟨fun s => ∫ t in (1:ℝ)..s, 1 / ϕ t,?_⟩
  intro s hs
  rw [one_mul]
  have hc : ContinuousOn (fun t => 1 / ϕ t) (Ioi 0) :=
    continuousOn_const.div P.smooth.continuousOn (fun t ht => (P.pos t ht).ne')
  have hi : IntervalIntegrable (fun t => 1 / ϕ t) volume 1 s := by
    apply ContinuousOn.intervalIntegrable
    exact hc.mono (fun _ hx => lt_of_lt_of_le (lt_min zero_lt_one hs) hx.1)
  exact intervalIntegral.integral_hasDerivAt_right hi
    (hc.stronglyMeasurableAtFilter isOpen_Ioi _ hs)
    (hc.continuousAt (Ioi_mem_nhds hs))

variable [IsFiniteMeasure μ]

theorem entropy_eq (H : Slab μ f ϕ T Y) (d : Datum f μ) (P : Speed ϕ)
    (Q : Primitive ϕ Φ 1) (ht : t ∈ Ico 0 T) :
    entropy μ Φ (Y t) = entropy μ Φ (Y 0) := by
  let _ := d.openPos
  let E := fun r => entropy μ Φ (Y r)
  have he (r) (hr : r ∈ Ico 0 T) : HasDerivWithinAt E 0 (Ico 0 T) r := by
    have hh := entropy_derivative_smooth (μ:=μ) (f:=f) H.solutionSmooth P Q H.equation r hr
    change HasDerivWithinAt E (1 * flux μ ϕ (Y r) (velocity f ϕ (Y r) (zeta μ ϕ (Y r))))
      (Ico 0 T) r at hh
    rwa [eq_3_3 P _ (d.volume _),mul_zero] at hh
  have hc := convex_Ico (𝕜:=ℝ) (0:ℝ) T
  have hu := Path.monotone (g':=fun _ => 0) hc he (fun _ _ => le_rfl)
  have hl := Path.monotone (g':=fun _ => -0) hc (g:=fun z => -E z)
    (fun z hz => (he z hz).neg) (fun _ _ => by simp)
  have h₀ : (0:ℝ) ∈ Ico 0 T := ⟨le_rfl,H.positive⟩
  exact le_antisymm (neg_le_neg_iff.mp (hl h₀ ht ht.1)) (hu h₀ ht ht.1)

theorem crossing (H : Slab μ f ϕ T Y) (K : Slab μ f ϕ U Z) (d : Datum f μ)
    (P : Speed ϕ) (h₀ : (Y 0).K = (Z 0).K) (ht : t ∈ Ico 0 T) (hu : t ∈ Ico 0 U) :
    ∃ w, (Z t).h w ≤ (Y t).h w := by
  let _ := d.openPos
  obtain ⟨Φ,Q⟩ := primitive P
  have he : entropy μ Φ (Y t) = entropy μ Φ (Z t) := by
    rw [H.entropy_eq d P Q ht,K.entropy_eq d P Q hu]
    unfold entropy Surface.h
    rw [h₀]
  have hm : StrictMonoOn Φ (Ioi 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioi _) Q.cont
    intro s hs
    rw [(Q s (interior_subset hs)).deriv,one_mul]
    exact one_div_pos.mpr (P.pos _ (interior_subset hs))
  by_contra! h
  have hp (w) : 0 < Φ ((Z t).h w) - Φ ((Y t).h w) :=
    sub_pos.mpr (hm ((Y t).pos w) ((Z t).pos w) (h w))
  have hc (M : Surface n) : Continuous (fun w => Φ (M.h w)) :=
    Q.cont.comp_continuous M.h.continuous (fun w => M.pos w)
  obtain ⟨v⟩ := directions_nonempty n
  have hv : 0 < ∫ w, Φ ((Z t).h w) - Φ ((Y t).h w) ∂μ :=
    ((hc (Z t)).sub (hc (Y t))).integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (HasCompactSupport.of_compactSpace _) (fun w => (hp w).le) (hp v).ne'
  rw [integral_sub (cint (hc (Z t))) (cint (hc (Y t)))] at hv
  exact (sub_pos.mp hv).ne he

end Slab

end Orlicz.Nonlocal
