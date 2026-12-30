import Orlicz.Caps
import Orlicz.Normalized
import Orlicz.Polar
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
noncomputable section
open Set Filter Topology MeasureTheory ConvexBody
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
namespace Orlicz
variable {n : ℕ}
variable {ϕ Φ : ℝ → ℝ} {μ : Measure (Directions n)} {f : Profile n}

/-- The primitive with base point 1 in (3-b). -/
def fromOne (ϕ : ℝ → ℝ) (s : ℝ) := ∫ t in (1:ℝ)..s, 1 / ϕ t

/-- The tail integral in (3-c) and (3-d). -/
def tailIntegral (ϕ : ℝ → ℝ) (s : ℝ) := ∫ t in Ioi s, 1 / ϕ t

def TailFinite (ϕ : ℝ → ℝ) : Prop :=
  ∀ s, 0 < s → IntegrableOn (fun t => 1 / ϕ t) (Ioi s)

/-- The four alternatives in Theorem 2.1. In case (3-c) the ratio in
the limit superior is eventually bounded above by a finite constant. -/
inductive EvenHypotheses (μ : Measure (Directions n)) (ϕ : ℝ → ℝ) (M : Surface n) : Prop
  | a (finite : ∀ s, 0 < s → IntervalIntegrable (fun t => 1 / ϕ t) volume 0 s)
      (growth : Tendsto (Approx.primitive ϕ) atTop atTop)
  | b (growth : Tendsto (fromOne ϕ) atTop atTop)
      (bound : ∃ C : ℝ, 0 < C ∧ LowerIntegral μ (fromOne ϕ) C)
  | c (finite : TailFinite ϕ)
      (growth : ∃ q : ℝ, -(n:ℝ)-1 < q ∧ q < 0 ∧
        IsBoundedUnder (· ≤ ·) (𝓝[>] (0:ℝ)) (fun s => tailIntegral ϕ s / s ^ q))
  | d (finite : TailFinite ϕ) (singular : Tendsto (tailIntegral ϕ) (𝓝[>] (0:ℝ)) atTop)
      (bound : ∃ C : ℝ, 0 < C ∧ UpperIntegral μ (tailIntegral ϕ) C ∧
        C < entropy μ (tailIntegral ϕ) M)

theorem Speed.inv_cont (P : Speed ϕ) : ContinuousOn (fun t => 1 / ϕ t) (Ioi 0) :=
  continuousOn_const.div P.smooth.continuousOn (fun t ht => (P.pos t ht).ne')

theorem Speed.primitive_one (P : Speed ϕ) : Primitive ϕ (fromOne ϕ) 1 := by
  intro s hs
  rw [one_mul]
  have hi : IntervalIntegrable (fun t => 1 / ϕ t) volume 1 s := by
    apply ContinuousOn.intervalIntegrable
    exact P.inv_cont.mono (fun x hx => lt_of_lt_of_le (lt_min zero_lt_one hs) hx.1)
  exact intervalIntegral.integral_hasDerivAt_right hi
    (P.inv_cont.stronglyMeasurableAtFilter isOpen_Ioi _ hs)
    (P.inv_cont.continuousAt (Ioi_mem_nhds hs))

theorem TailFinite.deriv (h : TailFinite ϕ) (P : Speed ϕ) :
    Primitive ϕ (tailIntegral ϕ) (-1) := by
  intro s hs
  have he : tailIntegral ϕ =ᶠ[𝓝 s] fun t => tailIntegral ϕ 1 - fromOne ϕ t := by
    filter_upwards [Ioi_mem_nhds hs] with t ht
    have hh : tailIntegral ϕ 1 - tailIntegral ϕ t = fromOne ϕ t :=
      intervalIntegral.integral_Ioi_sub_Ioi' (h 1 zero_lt_one) (h t ht)
    rw [← hh, sub_sub_cancel]
  simpa only [one_mul,neg_mul] using
    (((P.primitive_one s hs).const_sub (tailIntegral ϕ 1)).congr_of_eventuallyEq he)

theorem Primitive.increasing (P : Speed ϕ) (p : Primitive ϕ Φ 1) :
    MonotoneOn Φ (Ioi 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ioi _) p.cont
    (fun s hs => (p s (interior_subset hs)).differentiableAt.differentiableWithinAt)
  intro s hs
  rw [(p s (interior_subset hs)).deriv,one_mul]
  exact (one_div_pos.mpr (P.pos s (interior_subset hs))).le

theorem TailFinite.decreasing (h : TailFinite ϕ) (P : Speed ϕ) :
    AntitoneOn (tailIntegral ϕ) (Ioi 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ioi _) (h.deriv P).cont
    (fun s hs => (h.deriv P s (interior_subset hs)).differentiableAt.differentiableWithinAt)
  intro s hs
  rw [(h.deriv P s (interior_subset hs)).deriv,neg_one_mul]
  exact neg_nonpos.mpr (one_div_pos.mpr (P.pos s (interior_subset hs))).le


theorem TailFinite.positive (h : TailFinite ϕ) (P : Speed ϕ) :
    ∀ s, 0 < s → 0 < tailIntegral ϕ s := by
  intro s hs
  have hp : 0 ≤ᵐ[volume.restrict (Ioi s)] fun t => 1 / ϕ t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using
      (one_div_pos.mpr (P.pos t (hs.trans ht))).le
  apply (setIntegral_pos_iff_support_of_nonneg_ae hp (h s hs)).mpr
  apply lt_of_lt_of_le (isOpen_Ioi.measure_pos volume (nonempty_Ioi (a := s)))
  exact measure_mono fun t ht => ⟨(one_div_pos.mpr (P.pos t (hs.trans ht))).ne',ht⟩

theorem tail_limit (ϕ : ℝ → ℝ) : Tendsto (tailIntegral ϕ) atTop (𝓝 0) :=
  tendsto_integral_Ioi_zero tendsto_id

variable [IsFiniteMeasure μ]

/-- The upper bound in Lemma 3.3 for every surface with the prescribed
entropy and at least the initial volume. -/
theorem EvenHypotheses.bound (hn : 0 < n) (d : Datum f μ) (P : Speed ϕ)
    (M : Surface n) (h : EvenHypotheses μ ϕ M) :
    ∃ (Φ : ℝ → ℝ) (s b : ℝ), Primitive ϕ Φ s ∧ 0 < b ∧
       ∀ L : Surface n, OriginSymmetric L.K → vol M.K ≤ vol L.K →
        entropy μ Φ L = entropy μ Φ M → ∀ u, L.h u ≤ b := by
  rcases h with ⟨hi,ht⟩ | ⟨ht,C,_,hc⟩ | ⟨hi,q,hq,hq',C,hC⟩ | ⟨hi,_,C,_,hc,hg⟩
  · let A : Approx.Law ϕ := ⟨P.pos,P.smooth.continuousOn,hi,ht⟩
    have hp (s : ℝ) (hs : 0 < s) : 0 ≤ Approx.primitive ϕ s := by
      simpa only [show Approx.primitive ϕ 0 = 0 by simp [Approx.primitive]] using
        A.mono (mem_Ici.mpr le_rfl) hs.le hs.le
    obtain ⟨b,hb,hb'⟩ := cases_ab d A.primitive_eq.cont (A.primitive_eq.increasing P)
      (.inl ⟨rfl,hp⟩) ht (entropy μ (Approx.primitive ϕ) M)
    exact ⟨_,_,b,A.primitive_eq,hb,fun L hs _ => hb' L hs⟩
  · obtain ⟨b,hb,hb'⟩ := cases_ab d P.primitive_one.cont (P.primitive_one.increasing P)
      (.inr ⟨by simp [fromOne],hc⟩) ht (entropy μ (fromOne ϕ) M)
    exact ⟨_,_,b,P.primitive_one,hb,fun L hs _ => hb' L hs⟩
  · have hg : ∃ C : ℝ, ∀ᶠ s in 𝓝[>] (0:ℝ), tailIntegral ϕ s ≤ C * s ^ q := by
      refine ⟨C,?_⟩
      filter_upwards [eventually_mem_nhdsWithin, eventually_map.mp hC] with s hs h using
        (div_le_iff₀ (Real.rpow_pos_of_pos hs q)).mp h
    have he : 0 < entropy μ (tailIntegral ϕ) M := by
      let _ := d.openPos
      obtain ⟨u⟩ := directions_nonempty n
      have hcont := (hi.deriv P).cont.comp_continuous M.h.continuous (fun x => M.pos x)
      exact hcont.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := u)
        (HasCompactSupport.of_compactSpace _) (fun x => (hi.positive P _ (M.pos x)).le)
        (hi.positive P _ (M.pos u)).ne'
    obtain ⟨b,hb,hb'⟩ := case_c hn d (hi.deriv P).cont (hi.positive P) (hi.decreasing P)
      (tail_limit ϕ) hq hq' hg he (volume_positive M)
    exact ⟨_,_,b,hi.deriv P,hb,hb'⟩
  · obtain ⟨b,hb,hb'⟩ := case_d d (hi.deriv P).cont (hi.decreasing P) (hi.positive P)
      (tail_limit ϕ) hc hg
    exact ⟨_,_,b,hi.deriv P,hb,fun L hs _ => hb' L hs⟩

/-- Lemma 3.3. Apply the static estimates, entropy conservation and
monotonicity of the volume. The width estimate then bounds the inradius
and the normalization factor. -/
theorem lemma_3_3 (hn : 0 < n) (d : Datum f μ) (P : Speed ϕ) (M : Surface n)
    (assumptions : EvenHypotheses μ ϕ M) :
    ∃ (Φ : ℝ → ℝ) (s : ℝ), Primitive ϕ Φ s ∧
      ∀ X : Path n, X.M 0 = M → X.Normalized μ ϕ → X.Motion μ f ϕ Φ s →
      (∀ t ∈ X.D, OriginSymmetric (X.M t).K) → X.Controlled := by
  obtain ⟨Φ,s,b,p,hb,hu⟩ := assumptions.bound hn d P M
  refine ⟨Φ,s,p,fun X h₀ N H hs => Path.normalized_control H d P N hs hb ?_⟩
  intro t ht
  obtain ⟨he,hv⟩ := (Path.lemma_3_2 H d P N).2 t ht
  unfold Path.E at he
  unfold Path.V at hv
  rw [h₀] at he hv
  exact hu _ (hs t ht) hv he

/-- Theorem 2.1. The maximal normalized motion is global. Some sequence
of times tending to infinity yields smooth convergence to a stationary,
origin-symmetric hypersurface. -/
theorem theorem_2_1 (hn : 0 < n) (d : Datum f μ)
    (P : Speed ϕ) (M : Surface n) (hf : ∀ u, f (opposite u) = f u)
    (hs : OriginSymmetric M.K) (assumptions : EvenHypotheses μ ϕ M) :
    ∃ X : Path n, X.M 0 = M ∧ X.Normalized μ ϕ ∧ X.D = Ici 0 ∧ X.SmoothTime ∧
      (∀ t ∈ X.D, ∀ u, HasDerivWithinAt (fun z => X.h z u) (X.v f ϕ t u) X.D t) ∧
      (∀ t ∈ X.D, OriginSymmetric (X.M t).K) ∧
      ∃ L γ, X.Cluster f ϕ L γ ∧ OriginSymmetric L.K := by
  obtain ⟨Φ,s,p,hu⟩ := lemma_3_3 hn d P M assumptions
  obtain ⟨X,h₀,N,hsmooth,⟨H⟩,hi,C⟩ := Nonlocal.evolve hn M d P p Approx.orthogonal_opposite
    (even_iff.mpr hf) (even_iff.mpr hs)
  have hs' (t) (ht : t ∈ X.D) : OriginSymmetric (X.M t).K := even_iff.mp (hi t ht)
  obtain ⟨hD,L,γ,hL⟩ := Path.normalized_limit H d P N C (hu X h₀ N H hs')
  exact ⟨X,h₀,N,hD,hsmooth,H.equation,hs',L,γ,hL,even_iff.mp (hL.invariant hi)⟩

end Orlicz
