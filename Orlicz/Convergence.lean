import Orlicz.Unweighted
import Orlicz.Compactness
noncomputable section
open Set Filter Topology MeasureTheory ConvexBody
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
namespace Orlicz
variable {n : ℕ}
variable {ϕ Φ : ℝ → ℝ} {μ : Measure (Directions n)} {f : Profile n}


theorem dissipation_limit [IsFiniteMeasure μ] (P : Speed ϕ) {a : ℝ} (ha : 0 < a)
    {M : ℕ → Surface n} {L : Surface n} {η : ℕ → ℝ} {γ : ℝ}
    (hk : Tendsto (fun i => (M i).K) atTop (𝓝 L.K))
    (hs : Tendsto (fun i => (M i).σ) atTop (𝓝 L.σ)) (he : Tendsto η atTop (𝓝 γ))
    (hp : ∀ i u, a ≤ (M i).h u) :
    Tendsto (fun i => dissipation μ ϕ (M i) (velocity f ϕ (M i) (η i))) atTop
      (𝓝 (dissipation μ ϕ L (velocity f ϕ L γ))) := by
  let G : C(ℝ,ℝ) := ⟨fun s => ϕ (max a s),
    P.smooth.continuousOn.comp_continuous (continuous_const.max continuous_id)
      (fun s => ha.trans_le (le_max_left a s))⟩
  let W : C(ℝ,ℝ) := ⟨fun s => 1 / (max a s * G s),
    continuous_const.div ((continuous_const.max continuous_id).mul G.continuous)
      (fun s => (mul_pos (ha.trans_le (le_max_left a s))
        (P.pos _ (ha.trans_le (le_max_left a s)))).ne')⟩
  let F (z : Profile n × Profile n × ℝ) : Profile n :=
    (f * z.1 * G.comp z.1 * z.2.1 - ContinuousMap.const _ z.2.2 * z.1)^2 * W.comp z.1
  have hc : Continuous F := by
    have cg : Continuous (fun z : Profile n × Profile n × ℝ => G.comp z.1) :=
      G.continuous_postcomp.comp continuous_fst
    have cw : Continuous (fun z : Profile n × Profile n × ℝ => W.comp z.1) :=
      W.continuous_postcomp.comp continuous_fst
    have ce : Continuous (fun z : Profile n × Profile n × ℝ =>
        (ContinuousMap.const (Directions n) z.2.2 : Profile n)) := by
      apply ContinuousMap.continuous_of_continuous_uncurry
      exact continuous_fst.snd.snd
    exact ((((continuous_const.mul continuous_fst).mul cg).mul continuous_snd.fst).sub
      (ce.mul continuous_fst) |>.pow 2).mul cw
  have hf (B : Surface n) (r : ℝ) (hb : ∀ u, a ≤ B.h u) :
      (∫ u, F (B.h,B.σ,r) u ∂μ) = dissipation μ ϕ B (velocity f ϕ B r) := by
    apply integral_congr_ae
    refine ae_of_all _ fun u => ?_
    simp [F, G, W, max_eq_right (hb u), velocity, div_eq_mul_inv]
  have hh : Tendsto (fun i => (M i).h) atTop (𝓝 L.h) := supp_cont.continuousAt.tendsto.comp hk
  have hl (u) : a ≤ L.h u := ge_of_tendsto
    ((continuous_eval_const u).continuousAt.tendsto.comp hh) (Eventually.of_forall fun i => hp i u)
  rw [← hf L γ hl]
  exact ((Approx.integral_cont μ).continuousAt.tendsto.comp
    (hc.continuousAt.tendsto.comp (hh.prodMk_nhds (hs.prodMk_nhds he)))).congr (fun i => hf _ _ (hp i))

namespace Path
variable {X : Path n} {s : ℝ}

def Cluster (X : Path n) (f : Profile n) (ϕ : ℝ → ℝ) (L : Surface n) (γ : ℝ) :=
  0 < γ ∧ Stationary f ϕ L γ ∧ ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧
    (∀ i, t i ∈ X.D) ∧ X.Converges atTop t L ∧ Tendsto (X.η ∘ t) atTop (𝓝 γ)

variable [IsFiniteMeasure μ]

theorem subconvergence (H : X.Motion μ f ϕ Φ s) (d : Datum f μ) (P : Speed ϕ)
    (C : X.Continuation) (B : X.Controlled) {g : ℝ → ℝ} {R : ℝ}
    (hd : ∀ t ∈ X.D, HasDerivWithinAt g (X.J μ f ϕ t) X.D t)
    (hu : ∀ t ∈ X.D, g t ≤ R) :
    X.D = Ici 0 ∧ ∃ L γ, X.Cluster f ϕ L γ := by
  obtain ⟨hD,hk⟩ := H.continue_flow C B
  refine ⟨hD,?_⟩
  rw [hD] at hd hu
  obtain ⟨t,ht,ht₀,hj⟩ := small_derivative hd (fun t _ => dissipation_nonneg P _ _) hu
  obtain ⟨L,j,hj',hl⟩ := hk t ht
  have ⟨a,b,ha,_,hb⟩ := B
  have hm (i) : t i ∈ X.D := by rw [hD]; exact ht₀ i
  obtain ⟨u⟩ := directions_nonempty n
  obtain ⟨γ,hγ,k,hk',he⟩ := isCompact_Icc.tendsto_subseq
    (x := X.η ∘ t ∘ j) (fun i => (hb ⟨⟨t (j i),hm _⟩,u⟩).2)
  have hc : X.Converges atTop (t ∘ j ∘ k) L :=
    ⟨fun m => (hl.1 m).comp_tendsto hk'.tendsto_atTop,
      hl.2.1.comp hk'.tendsto_atTop,hl.2.2.comp hk'.tendsto_atTop⟩
  refine ⟨L,γ,ha.trans_le hγ.1,?_,t ∘ j ∘ k,ht.comp (hj'.tendsto_atTop.comp hk'.tendsto_atTop),
    fun _ => hm _,hc,he⟩
  let _ := d.openPos
  apply (lemma_3_2_equality (μ := μ) P L γ).mp
  have hu := unweighted d P B hm hj
  exact unweighted_zero (M := X.M ∘ t ∘ j ∘ k) d P ha hc.2.1 hc.2.2 he
    (fun i v => (hb ⟨⟨t (j (k i)),hm _⟩,v⟩).1.1)
    (hu.comp (hj'.tendsto_atTop.comp hk'.tendsto_atTop))

theorem normalized_limit (H : X.Motion μ f ϕ Φ s) (d : Datum f μ) (P : Speed ϕ)
    (N : X.Normalized μ ϕ) (C : X.Continuation) (B : X.Controlled) :
    X.D = Ici 0 ∧ ∃ L γ, X.Cluster f ϕ L γ := by
  apply subconvergence H d P C B (lemma_3_2 H d P N).1 (R := (2*B.choose_spec.choose)^(n+1))
  obtain ⟨u⟩ := directions_nonempty n
  intro t ht
  exact vol_upper B.choose_spec.choose_spec.2.1
    (fun z => (B.choose_spec.choose_spec.2.2 ⟨⟨t,ht⟩,z⟩).1.2)

omit [IsFiniteMeasure μ] in
theorem Cluster.invariant {L : Surface n} {γ : ℝ} {G : Symmetry n}
    (h : X.Cluster f ϕ L γ) (hi : ∀ t ∈ X.D, Invariant G (X.h t)) : Invariant G L.h := by
  obtain ⟨_,_,t,_,ht,hk,_⟩ := h
  have he (u) : Tendsto (fun i => X.h (t i) u) atTop (𝓝 (L.h u)) :=
    (continuous_eval_const u).continuousAt.tendsto.comp (supp_cont.continuousAt.tendsto.comp hk.2.1)
  exact fun g hg u => tendsto_nhds_unique
    ((he (g u)).congr fun i => hi _ (ht i) g hg u) (he u)

end Path
end Orlicz
