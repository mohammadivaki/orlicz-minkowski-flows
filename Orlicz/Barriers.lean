import Orlicz.Convergence
import Orlicz.Approx
noncomputable section
open Set Filter Topology MeasureTheory ConvexBody
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
namespace Orlicz
variable {n : ℕ}
variable {ϕ Φ : ℝ → ℝ} {μ : Measure (Directions n)} {f : Profile n}


/-- Uniform thresholds at the extrema of f, as in Theorem 2.3(2). -/
structure Separation (f : Profile n) (ϕ : ℝ → ℝ) : Prop where
  small : ∀ᶠ z in 𝓝[>] (0:ℝ), ∀ u, 1 < f u * ϕ z * z^n
  large : ∀ᶠ z in atTop, ∀ u, f u * ϕ z * z^n < 1

namespace Path
variable {X : Path n} {s : ℝ}

theorem Motion.lower (H : X.Motion μ f ϕ Φ s) {B : ℝ}
    (hu : ∀ t ∈ X.D, X.η t ≤ B)
    (hsmall : ∀ᶠ z in 𝓝[>] (0:ℝ), ∀ u, B < f u * ϕ z * z^n) :
    ∃ a : ℝ, 0 < a ∧ ∀ t ∈ X.D, ∀ u, a ≤ X.h t u := by
  obtain ⟨a,ha,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hsmall
  obtain ⟨v,_,hv⟩ := isCompact_univ.exists_isMinOn
    ⟨Classical.choice (directions_nonempty n),mem_univ _⟩ (X.h 0).continuous.continuousOn
  refine ⟨min a (X.h 0 v),lt_min ha ((X.M 0).pos v),fun t ht u => ?_⟩
  let F := H.frame
  obtain ⟨x,hx,hmin⟩ := F.minimum F.sh ⟨⟨t,ht⟩,u⟩
  apply le_trans _ hx
  rcases hmin with h0|⟨hd,hH⟩
  · unfold height
    rw [H.initial x h0]
    exact (min_le_right _ _).trans (hv (mem_univ _))
  apply (min_le_left _ _).trans
  by_contra! h
  have he := hs (show X.height x ∈ Ioo 0 a from ⟨F.ph x,h⟩) x.2
  have hr : X.height x ^ n ≤ X.det x := by
    rw [F.det]
    simpa using Finset.prod_le_prod₀ (s := Finset.univ)
      (f := fun _ : Fin n => X.height x) (g := X.r x) (fun _ _ => (F.ph x).le)
      (fun i _ => sub_nonneg.mp ((F.radii x i) ▸ hH i : 0 ≤ X.r x i - X.height x))
  have hl := (hu x.1.val x.1.prop).trans_lt (he.trans_le
    (mul_le_mul_of_nonneg_left hr (mul_pos (F.pf x) (F.pϕ _ (F.ph x))).le))
  rw [F.motion] at hd
  change f x.2 * X.height x * ϕ (X.height x) * X.det x - X.η x.1.val * X.height x ≤ 0 at hd
  linarith only [mul_lt_mul_of_pos_right hl (F.ph x),hd]

theorem Motion.local_control (H : X.Motion μ f ϕ Φ s) (N : X.Local) (S : Separation f ϕ) :
    X.Controlled := by
  obtain ⟨a,ha,h₁⟩ := H.lower (fun t ht => (N t ht).le) S.small
  obtain ⟨b,hb⟩ := eventually_atTop.1 S.large
  obtain ⟨v,_,hv⟩ := isCompact_univ.exists_isMaxOn
    ⟨Classical.choice (directions_nonempty n),mem_univ _⟩ (X.h 0).continuous.continuousOn
  apply join_bounds ha (((X.M 0).pos v).trans_le (le_max_left _ b)) zero_lt_one _
    (fun t ht => (show X.η t ∈ Icc 1 1 by rw [N t ht]; exact ⟨le_rfl,le_rfl⟩))
  intro t ht u
  refine ⟨h₁ t ht u,?_⟩
  let F := H.frame
  obtain ⟨x,hx,hmax⟩ := F.maximum F.sh ⟨⟨t,ht⟩,u⟩
  apply hx.trans
  rcases hmax with h0|⟨hd,hH⟩
  · unfold height
    rw [H.initial x h0]
    exact (hv (mem_univ _)).trans (le_max_left _ _)
  apply le_trans _ (le_max_right _ _)
  by_contra! h
  have hr : X.det x ≤ X.height x ^ n := by
    rw [F.det]
    simpa using Finset.prod_le_prod₀ (s := Finset.univ)
      (f := X.r x) (g := fun _ : Fin n => X.height x) (fun i _ => (F.pr x i).le)
      (fun i _ => sub_nonpos.mp ((F.radii x i) ▸ (hH i).2 : X.r x i - X.height x ≤ 0))
  have hl := (mul_le_mul_of_nonneg_left hr
    (mul_pos (F.pf x) (F.pϕ _ (F.ph x))).le).trans_lt (hb _ h.le x.2)
  rw [F.motion] at hd
  change 0 ≤ f x.2 * X.height x * ϕ (X.height x) * X.det x - X.η x.1.val * X.height x at hd
  rw [N _ x.1.prop] at hd
  linarith only [mul_lt_mul_of_pos_right hl (F.ph x),hd]

theorem perturbed_barrier (d : Datum f μ) {ε : ℝ} (he : 0 < ε) (B : ℝ) :
    ∀ᶠ z in 𝓝[>] (0:ℝ), ∀ u, B < f u * Approx.perturbed n ϕ ε z * z^n := by
  obtain ⟨v,_,hv⟩ := isCompact_univ.exists_isMinOn
    ⟨Classical.choice (directions_nonempty n),mem_univ _⟩ f.continuous.continuousOn
  filter_upwards [Ioo_mem_nhdsGT he,
    (tendsto_rpow_neg_nhdsGT_zero (neg_neg_of_pos he)).eventually
      (eventually_gt_atTop (B / f v))] with z hz h u
  rw [Approx.perturbed_small n ϕ he hz.2.le,mul_assoc,← Real.rpow_natCast,
    ← Real.rpow_add hz.1,show -(n:ℝ)-ε+n = -ε by ring]
  exact ((div_lt_iff₀' (d.pos v)).mp h).trans_le
    (mul_le_mul_of_nonneg_right (hv (mem_univ u)) (Real.rpow_nonneg hz.1.le _))

theorem local_cluster [IsFiniteMeasure μ] (H : X.Motion μ f ϕ Φ 1)
    (d : Datum f μ) (P : Speed ϕ) (N : X.Local) (S : Separation f ϕ)
    (C : X.Continuation) (hc : ContinuousOn Φ (Ioi 0)) :
    X.D = Ici 0 ∧ ∃ L, X.Cluster f ϕ L 1 := by
  have B := H.local_control N S
  obtain ⟨a,b,ha,hb,h⟩ := B
  have hr (t) (ht : t ∈ X.D) (u) : X.h t u ∈ Icc a b := (h ⟨⟨t,ht⟩,u⟩).1
  obtain ⟨u⟩ := directions_nonempty n
  obtain ⟨z,_,hz⟩ := isCompact_Icc.exists_isMinOn ⟨_,hr 0 X.start u⟩
    (hc.mono fun _ hy => ha.trans_le hy.1)
  have he (t) (ht : t ∈ X.D) : μ.real univ * Φ z ≤ X.E μ Φ t := by
    have hi : Integrable (fun u => Φ (X.h t u)) μ :=
      cint (hc.comp_continuous (X.h t).continuous (fun x => (X.M t).pos x))
    simpa only [integral_const,smul_eq_mul,entropy,E] using
      integral_mono (integrable_const (Φ z)) hi (fun x => hz (hr t ht x))
  obtain ⟨hD,L,γ,hL⟩ := subconvergence H d P C ⟨a,b,ha,hb,h⟩
    (lemma_3_2_local H P N) (R := (2*b)^(n+1)-μ.real univ*Φ z)
    (fun t ht => sub_le_sub (vol_upper hb (fun x => (hr t ht x).2)) (he t ht))
  obtain ⟨t,_,ht,_,hγ⟩ := hL.2.2
  have h₁ : γ = 1 := tendsto_nhds_unique hγ
    (tendsto_const_nhds.congr fun i => (N _ (ht i)).symm)
  exact ⟨hD,L,h₁ ▸ hL⟩

end Path
end Orlicz
