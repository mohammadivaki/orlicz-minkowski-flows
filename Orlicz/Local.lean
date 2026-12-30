import Orlicz.LocalContinuation
import Orlicz.Trapping
import Orlicz.Separation
import Orlicz.EvenFlow
noncomputable section
open Set Filter Topology MeasureTheory ConvexBody
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
namespace Orlicz
variable {n : ℕ}
variable {ϕ Φ : ℝ → ℝ} {μ : Measure (Directions n)} {f : Profile n}

variable [IsFiniteMeasure μ]

namespace Path
variable {X : Path n} {L : Surface n}

theorem vanishing (d : Datum f μ) (P : Speed ϕ) (ψ : Profile n)
    (t : ℝ) (hz : X.J μ f ϕ t = 0) : (∫ u, ψ u * X.v f ϕ t u ∂area n) = 0 := by
  let _ := d.openPos
  have hs := (lemma_3_2_equality (μ := μ) (f := f) P (X.M t) (X.η t)).mp hz
  have h (u) : X.v f ϕ t u = 0 := by
    unfold v velocity
    rw [← hs u]
    ring
  simp [h]

set_option maxHeartbeats 1000000 in
/-- It suffices to assume the gradient inequality near the one stationary
hypersurface obtained by smooth subconvergence. -/
theorem full_limit (H : X.Evolution f ϕ) (d : Datum f μ) (P : Speed ϕ) (p : Primitive ϕ Φ 1)
    (N : X.Local) (C : X.Continuation) (B : X.Controlled) (hL : X.Cluster f ϕ L 1)
    (I : GradientAt μ f ϕ Φ L) : SmoothLimit atTop X.M L := by
  have A := H.motion d P p
  obtain ⟨hd,K⟩ := A.continue_flow C B
  obtain ⟨_,_,t,ht,htD,hk,_⟩ := hL
  have he := energy_limit (μ := μ) (t := t) p.cont B htD hk.2.1
  have hf := lemma_3_2_local A P N
  have hn (z) (_ : z ∈ X.D) : 0 ≤ X.J μ f ϕ z := dissipation_nonneg P _ _
  have hm := monotone X.interval hf hn
  have hg : Tendsto (fun z => energy μ Φ (X.M z)) atTop (𝓝 (energy μ Φ L)) :=
    monotone_tail_limit (hd ▸ hm : MonotoneOn (fun z => X.V z - X.E μ Φ z) (Ici 0)) ht he
  have hu (z) (hz : z ∈ X.D) : energy μ Φ (X.M z) ≤ energy μ Φ L := by
    apply ge_of_tendsto hg
    filter_upwards [eventually_ge_atTop z] with y hy
    exact hm hz (hd.symm ▸ mem_Ici.mpr ((mem_Ici.mp (X.times hz)).trans hy)) hy
  obtain ⟨c,hc,hang⟩ := angle d P B N
  rw [hd] at hf hn hang hu
  obtain ⟨θ,C',δ,T,hθ,ht₁,hC,hδ,hT,hlocal⟩ := local_gradient I K hu
  have hI : ∀ᶠ z in atTop, (energy μ Φ L - energy μ Φ (X.M z)) ^ (1-θ) ≤
      C' * norm2 (grad f ϕ (X.M z)) := by
    by_cases hr : ∃ r ∈ Ici (0:ℝ), energy μ Φ (X.M r) = energy μ Φ L
    · obtain ⟨r,hr,hhr⟩ := hr
      have hmon := monotone (convex_Ici _) hf hn
      filter_upwards [eventually_ge_atTop r] with z hz
      have hz₀ : z ∈ Ici (0:ℝ) := le_trans hr hz
      have hE := le_antisymm (hu z hz₀) (hhr.ge.trans (hmon hr hz₀ hz))
      rw [hE,sub_self,Real.zero_rpow (sub_pos.mpr ht₁).ne']
      exact mul_nonneg hC.le (Real.sqrt_nonneg _)
    push Not at hr
    have hg' (z) (hz : z ∈ Ici (0:ℝ)) := lt_of_le_of_ne (hu z hz) (hr z hz)
    have hcont : ContinuousOn X.h (Ici 0) := by
      rw [← hd,continuousOn_iff_continuous_domRestrict]
      exact ContinuousMap.continuous_of_continuous_uncurry _ H.smooth.height_cont
    let F (z : ℝ) := (energy μ Φ L - energy μ Φ (X.M z)) ^ θ
    have hF : Tendsto F atTop (𝓝 0) := by
      simpa only [F,sub_self,Real.zero_rpow hθ.ne'] using
        ((tendsto_const_nhds (x := energy μ Φ L)).sub hg).rpow_const (Or.inr hθ.le)
    have ht' : ∀ᶠ z in atTop, dist (X.h z) L.h ≤ δ := by
      apply close_on_tail K hcont ht hk hδ hT hF
      intro ψ
      refine ⟨norm2 ψ*C'/(θ*c),?_⟩
      intro x y hx hxy hclose
      have hq := test_deriv H.smooth P H.equation ψ
      rw [hd] at hq
      exact length_interval (p := fun z => test ψ (X.M z))
        (q := fun z => ∫ u, ψ u * X.v f ϕ z u ∂area n)
        (E := fun z => X.V z - X.E μ Φ z) (D := X.J μ f ϕ)
        (G := fun z => norm2 (grad f ϕ (X.M z))) (V := fun z => norm2 (X.v f ϕ z))
        (B := norm2 ψ) (hT.trans hx) hxy hf hn hq hc hC hθ (Real.sqrt_nonneg _) hang
        (fun z _ => pairing_bound ψ _ (P.vcont (X.M z) (X.η z))) (fun _ _ => Real.sqrt_nonneg _)
        hg' (fun z hz => hlocal z (hx.trans hz.1) (hclose z hz))
    filter_upwards [eventually_ge_atTop T, ht'] with z hz hz' using hlocal z hz hz'
  apply smooth_of_tests K
  intro ψ
  have hq := test_deriv H.smooth P H.equation ψ
  rw [hd] at hq
  exact length_estimate (p := fun z => test ψ (X.M z))
    (q := fun z => ∫ u, ψ u * X.v f ϕ z u ∂area n)
    (E := fun z => X.V z - X.E μ Φ z) (D := X.J μ f ϕ)
    (G := fun z => norm2 (grad f ϕ (X.M z))) (V := fun z => norm2 (X.v f ϕ z))
    (B := norm2 ψ) ht (test_limit (M := X.M ∘ t) hk.2.1 ψ)
    he hf hn hq hc hC hθ (Real.sqrt_nonneg _) hang
    (fun z _ => pairing_bound ψ _ (P.vcont (X.M z) (X.η z))) (fun _ _ => Real.sqrt_nonneg _)
    (fun z _ => vanishing d P ψ z) hI

end Path

/-- The conclusion obtained in Section 3.2 before invoking [2]. -/
theorem theorem_2_3_subsequence (hn : 0 < n) (d : Datum f μ) (P : Speed ϕ)
    (S : SeparatedLimits f ϕ) (M : Surface n) :
    ∃ X : Path n, X.M 0 = M ∧ X.Local ∧ X.D = Ici 0 ∧
      Nonempty (X.Evolution f ϕ) ∧ X.Continuation ∧ ∃ L, X.Cluster f ϕ L 1 := by
  obtain ⟨X,hX,N,⟨H⟩,C⟩ := local_flow hn M d.smooth d.pos P
  obtain ⟨hd,L,hL⟩ := Path.local_cluster (H.motion d P P.primitive_one) d P N
    (S.separation d.pos) C P.primitive_one.cont
  exact ⟨X,hX,N,hd,⟨H⟩,C,L,hL⟩

/-- The full length argument requires the gradient inequality near the
limiting energy. It is an explicit hypothesis here. -/
theorem theorem_2_3 (hn : 0 < n) (d : Datum f μ) (P : Speed ϕ)
    (S : SeparatedLimits f ϕ) (M : Surface n)
    (I : Path.GradientInequality μ f ϕ (fromOne ϕ)) :
    ∃ X : Path n, X.M 0 = M ∧ X.Local ∧ X.D = Ici 0 ∧ X.SmoothTime ∧
      (∀ t ∈ X.D, ∀ u, HasDerivWithinAt (fun z => X.h z u) (X.v f ϕ t u) X.D t) ∧
      ∃ L, Stationary f ϕ L 1 ∧ SmoothLimit atTop X.M L := by
  obtain ⟨X,hX,N,hd,⟨H⟩,C,L,hL⟩ := theorem_2_3_subsequence hn d P S M
  have B := (H.motion d P P.primitive_one).local_control N (S.separation d.pos)
  exact ⟨X,hX,N,hd,H.smooth,H.equation,L,hL.2.1,Path.full_limit H d P P.primitive_one N C B hL (I L hL.2.1)⟩

end Orlicz
