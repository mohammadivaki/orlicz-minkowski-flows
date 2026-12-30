import Orlicz.Perturbation
noncomputable section
open Set Filter Topology MeasureTheory ConvexBody
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
namespace Orlicz
variable {n : ℕ}
variable {ϕ Φ : ℝ → ℝ} {μ : Measure (Directions n)} {f : Profile n}
open Approx
variable [IsFiniteMeasure μ] {G : Symmetry n} {a b w v : ℝ}

variable {p : ℕ → ℝ → ℝ} {ν : ℕ → Measure (Directions n)} [∀ i, IsFiniteMeasure (ν i)]

theorem widthBound_anti {c : ℝ} (hc : 0 < c) (h : c ≤ b) :
    widthBound n b ≤ widthBound n c :=
  div_le_div_of_nonneg_left (unitVolume_pos _).le (by positivity)
    (pow_le_pow_left₀ (by positivity) (by linarith) _)

omit [IsFiniteMeasure μ] in
theorem Solvable.enlarge {c e : ℝ} (hc : 0 < c) (h : c ≤ b) (ha : a ≤ e)
    (s : Solvable μ ϕ G e c) : Solvable μ ϕ G a b := by
  obtain ⟨K,γ,H,hγ,hK⟩ := s
  exact ⟨K,γ,⟨H.origin,fun u => Icc_subset_Icc ha h (H.support u),
    fun u => (widthBound_anti hc h).trans (H.width u),H.volume,H.invariant⟩,hγ,hK⟩

theorem measure_passage (hb : 0 < b) (hab : a ≤ b) (hw : Weak ν μ)
    (hc : ContinuousOn (fun s => 1 / ϕ s) (Icc a b))
    (hs : ∀ᶠ i in atTop, Solvable (ν i) ϕ G a b)
    {l L : ℝ} (hl : 0 < l) (hL : 0 < L)
    (hm : ∀ᶠ i in atTop, ∀ K, Size G a b (widthBound n b) (unitVolume n) K →
      (∫ u, supp K u / ϕ (supp K u) ∂ν i) ∈ Icc l L) :
    Solvable μ ϕ G a b := by
  have hv := unitVolume_pos n
  let c := ((n:ℝ)+1)*unitVolume n/L
  let C := ((n:ℝ)+1)*(2*b)^(n+1)/l
  have hp : 0 < c := by unfold c; positivity
  obtain ⟨K,γ,H,hγ,hK⟩ := selection (p := fun _ => ϕ)
    (G := G) (w := widthBound n b) (v := unitVolume n) (l := c) (r := C)
    hb hab hc (by
      apply Metric.tendstoUniformlyOn_iff.mpr
      exact fun _ h => Eventually.of_forall fun _ _ _ => by simpa) hw (by
      filter_upwards [hs,hm] with i hi hi'
      obtain ⟨K,γ,H,_,h⟩ := hi
      have hh := hi' K H
      exact ⟨hc,K,γ,H,ratio_bounds hb hv hl (fun u => (H.support u).2) H.volume hh
        ((eq_div_iff (hl.trans_le hh.1).ne').mpr h.balance.symm),h⟩)
  exact ⟨K,γ,H,hp.trans_le hγ.1,hK⟩

/-- Smooth speeds, with the original measure. The bound depends on the
minimum of the Orlicz norms for μ and is independent of the approximating densities. -/
theorem smooth_general (hn : 0 < n) (A : Assumption ϕ) (P : Speed ϕ)
    (hμ : Spanning μ) (hG : Orthogonal G) (hm : MeasureInvariant G μ) :
    Solvable μ ϕ G 0 (4 / minGauge (primitive ϕ) μ hat) := by
  let _ := directions_nonempty n
  obtain ⟨f,ν,hν,hf,hw⟩ := smooth_approximation μ G hG hm
  obtain ⟨hδ,hg⟩ := eq412 _ A.law.cont_primitive A.law.mono (by simp) A.growth
    μ hat hat_cont hat_nonneg hμ ν hw
  let b := 4 / minGauge (primitive ϕ) μ hat
  have hp : 0 < minGauge (primitive ϕ) μ hat := by linarith
  have hb : 0 < b := div_pos (by norm_num) hp
  obtain ⟨l,L,hl,hL,h⟩ := lemma45 n hn A μ (supp '' Family n (widthBound n b) b)
    ((compact_family hb.le).image supp_cont) family_nonneg
    (family_positive (widthBound_pos hb) hμ)
  obtain ⟨N,hN⟩ := h ν hw
  obtain ⟨_,hN'⟩ := hN.exists
  apply measure_passage hb hb.le hw (A.inv_cont.mono Icc_subset_Ici_self) _ hl hL
  · filter_upwards [eventually_ge_atTop N] with i hi K hK
    exact (hN' i hi (supp K) ⟨K,⟨hK.support,hK.width⟩,rfl⟩).1
  filter_upwards [hg] with i hi
  have hu : radiusBound (ν i) ϕ ≤ b := by
    apply (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) hδ hi).trans
    unfold b
    rw [div_div_eq_mul_div]
    norm_num
  exact (corollary_4_7 hn (hf i).1 P A hG (hf i).2).enlarge
    (radius_pos A.law (hf i).1.spanning) hu le_rfl

/-- A further approximation in the speed. The multiplier tends to the
quotient of the limiting volume integral and the limiting denominator. -/
theorem speed_passage (hb : 0 < b) (hab : a ≤ b)
    (hc : ContinuousOn (fun s => 1 / ϕ s) (Icc a b))
    (hp : ∀ i, ContinuousOn (fun s => 1 / p i s) (Icc a b))
    (hu : TendstoUniformlyOn (fun i s => 1 / p i s) (fun s => 1 / ϕ s) atTop (Icc a b))
    (hs : ∀ᶠ i in atTop, Solvable μ (p i) G a b)
    (hm : ∀ K, Size G a b (widthBound n b) (unitVolume n) K →
      0 < ∫ u, supp K u / ϕ (supp K u) ∂μ) :
    Solvable μ ϕ G a b := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 hs
  let m := fun i : ℕ => i + N
  have hmt : Tendsto m atTop atTop := tendsto_atTop_mono (fun _ => Nat.le_add_right _ _) tendsto_id
  choose K γ hK hg eq using fun i => hN (m i) (Nat.le_add_left _ _)
  obtain ⟨L,j,hj,hL⟩ := blaschke_selection (K := K) hb.le
    (fun i => norm_le_of_supp_le hb.le (fun u => ((hK i).support u).2))
  have hl := size_limit hL (Eventually.of_forall fun i => hK (j i))
  have ht := supp_cont.continuousAt.tendsto.comp hL
  have hi := inv_comp hab (g := fun i s => 1 / p (m (j i)) s) (fun i => hp _)
    hc (hu.comp_tendsto (hmt.comp hj.tendsto_atTop)) ht (fun i => (hK (j i)).support) hl.support
  have hd : Tendsto (fun i => ∫ u, supp (K (j i)) u / p (m (j i)) (supp (K (j i)) u) ∂μ)
      atTop (𝓝 (∫ u, supp L u / ϕ (supp L u) ∂μ)) := by
    simpa only [Function.comp_def, mul_apply,ContinuousMap.coe_mk,mul_one_div] using
      (integral_cont μ).continuousAt.tendsto.comp (ht.mul hi)
  have he := (Convex.continuous_volumeReal_convexBody.continuousAt.tendsto.comp hL).const_mul
    ((n:ℝ)+1)
  have hd₀ := hm L hl
  have hv := (unitVolume_pos n).trans_le hl.volume
  let c := ((n:ℝ)+1) * vol L / ∫ u, supp L u / ϕ (supp L u) ∂μ
  have hγ : Tendsto (γ ∘ j) atTop (𝓝 c) := by
    apply (he.div hd hd₀.ne').congr'
    filter_upwards [hd.eventually (lt_mem_nhds hd₀)] with i hi'
    exact ((eq_div_iff hi'.ne').mpr (eq (j i)).balance.symm).symm
  refine ⟨L,c,hl,div_pos (mul_pos (by positivity) hv) hd₀,?_⟩
  exact weak_limit (p := fun i => p (m (j i))) (ν := fun _ => μ) hab (fun _ => hp _)
    hc (hu.comp_tendsto (hmt.comp hj.tendsto_atTop)) (fun _ => tendsto_const_nhds)
    hL hγ (fun _ => (hK _).support) hl.support (fun _ => eq _)

theorem theorem_2_7 (hn : 0 < n) (A : Assumption ϕ)
    (hμ : Spanning μ) (hG : Orthogonal G) (hm : MeasureInvariant G μ) :
    ∃ (K : Body n) (γ : ℝ), Admissible K ∧ Invariant G (supp K) ∧
      0 < γ ∧ WeakSolution μ ϕ K γ := by
  let _ := directions_nonempty n
  obtain ⟨p,hp,hu,hle,ht⟩ := A.approximation
  obtain ⟨hg,hg'⟩ := minGauge_eventually A.law (fun i => (hp i).2.law) hle ht
    μ hat hat_cont hat_nonneg hμ
  let b := 4 / (minGauge (primitive ϕ) μ hat / 2)
  have hb : 0 < b := div_pos (by norm_num) (half_pos hg)
  have hs : ∀ᶠ i in atTop, Solvable μ (p i) G 0 b := by
    filter_upwards [hg'] with i hi
    exact (smooth_general hn (hp i).2 (hp i).1 hμ hG hm).enlarge
      (div_pos (by norm_num) ((half_pos hg).trans_le hi))
      (div_le_div_of_nonneg_left (by norm_num) (half_pos hg) hi) le_rfl
  obtain ⟨K,c,H,hc,he⟩ := speed_passage hb hb.le (A.inv_cont.mono Icc_subset_Ici_self)
    (fun i => (hp i).2.inv_cont.mono Icc_subset_Ici_self) (hu.mono Icc_subset_Ici_self) hs
    (by
      intro L hL
      have hi := family_positive (widthBound_pos hb) hμ (supp L)
        ⟨L,⟨hL.support,hL.width⟩,rfl⟩
      have hj := cint (ν := μ) ((ratio_cont A).comp_continuous (supp L).continuous
        (fun u => (hL.support u).1))
      apply (integral_pos_iff_support_of_nonneg
        (fun u => div_nonneg (hL.support u).1 (A.nonneg (hL.support u).1)) hj).mpr
      exact hi.trans_le (measure_mono fun u h => (div_pos h (A.pos _ h)).ne'))
  exact ⟨K,c,⟨H.origin,interior_of_volume ((unitVolume_pos n).trans_le H.volume)⟩,
    H.invariant,hc,he⟩
end Orlicz
