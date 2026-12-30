import Orlicz.Area
noncomputable section
open Set Filter Topology MeasureTheory ConvexBody
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
namespace Orlicz
variable {n : ℕ}
variable {ϕ Φ : ℝ → ℝ} {μ : Measure (Directions n)} {f : Profile n}


def Weak (ν : ℕ → Measure (Directions n)) (μ : Measure (Directions n)) :=
  ∀ ψ : Profile n, Tendsto (fun i => ∫ u, ψ u ∂ν i) atTop (𝓝 (∫ u, ψ u ∂μ))

def Admissible (K : Body n) :=
  (0 : Ambient n) ∈ K ∧ (interior (K : Set (Ambient n))).Nonempty

theorem interior_of_volume {K : Body n} (hp : 0 < vol K) :
    (interior (K : Set (Ambient n))).Nonempty := by
  by_contra h
  have he : volume (K : Set (Ambient n)) = 0 :=
    K.convex.addHaar_eq_zero_iff_interior_eq_empty.mpr (not_nonempty_iff_eq_empty.mp h)
  simp [vol, Measure.real, he] at hp

theorem zero_limit {K : ℕ → Body n} {L : Body n} (ht : Tendsto K atTop (𝓝 L))
    (h : ∀ᶠ i in atTop, (0 : Ambient n) ∈ K i) : (0 : Ambient n) ∈ L := by
  change (0 : Ambient n) ∈ (L : Set (Ambient n))
  rw [L.isCompact.isClosed.mem_iff_infDist_zero L.nonempty]
  refine le_antisymm ?_ Metric.infDist_nonneg
  have hg := ht.dist (tendsto_const_nhds (x := L))
  rw [dist_self] at hg
  exact ge_of_tendsto hg (h.mono fun i hi =>
    Metric.infDist_le_hausdorffDist_of_mem hi ConvexBody.hausdorffEDist_ne_top)

theorem inv_comp {a b : ℝ} (hab : a ≤ b) {g : ℕ → ℝ → ℝ} {w : ℝ → ℝ}
    (hc : ∀ i, ContinuousOn (g i) (Icc a b)) (hw : ContinuousOn w (Icc a b))
    (hu : TendstoUniformlyOn g w atTop (Icc a b))
    {h : ℕ → Profile n} {k : Profile n} (hh : Tendsto h atTop (𝓝 k))
    (hb : ∀ i u, h i u ∈ Icc a b) (hk : ∀ u, k u ∈ Icc a b) :
    Tendsto (fun i => (⟨fun u => g i (h i u),
      (hc i).comp_continuous (h i).continuous (hb i)⟩ : Profile n))
      atTop (𝓝 ⟨fun u => w (k u), hw.comp_continuous k.continuous hk⟩) := by
  let W : C(ℝ,ℝ) := ⟨fun x => w (min (max x a) b),
    hw.comp_continuous ((continuous_id.max continuous_const).min continuous_const)
      fun x => ⟨le_min (le_max_right _ _) hab, min_le_right _ _⟩⟩
  have he (x : ℝ) (hx : x ∈ Icc a b) : W x = w x := by simp [W,max_eq_left hx.1,min_eq_left hx.2]
  have h₁ := ContinuousMap.tendsto_iff_tendstoUniformly.mp (W.continuous_postcomp.continuousAt.tendsto.comp hh)
  apply ContinuousMap.tendsto_iff_tendstoUniformly.mpr
  rw [Metric.tendstoUniformly_iff] at h₁ ⊢
  intro δ hδ
  filter_upwards [h₁ (δ/2) (half_pos hδ),
    Metric.tendstoUniformlyOn_iff.mp hu (δ/2) (half_pos hδ)] with i hi hi'
  intro u
  have h₀ : dist (W (k u)) (W (h i u)) < δ/2 := hi u
  rw [he _ (hk u),he _ (hb i u)] at h₀
  exact (dist_triangle (w (k u)) (w (h i u)) (g i (h i u))).trans_lt
    (by linarith only [h₀, hi' _ (hb i u)])

theorem weak_limit {ν : ℕ → Measure (Directions n)} [∀ i, IsFiniteMeasure (ν i)]
    [IsFiniteMeasure μ] {K : ℕ → Body n} {L : Body n} {γ : ℕ → ℝ} {c : ℝ}
    {a b : ℝ} (hab : a ≤ b) {p : ℕ → ℝ → ℝ}
    (hp : ∀ i, ContinuousOn (fun s => 1 / p i s) (Icc a b))
    (hc : ContinuousOn (fun s => 1 / ϕ s) (Icc a b))
    (hu : TendstoUniformlyOn (fun i s => 1 / p i s) (fun s => 1 / ϕ s) atTop (Icc a b))
    (hw : Weak ν μ) (hK : Tendsto K atTop (𝓝 L)) (hg : Tendsto γ atTop (𝓝 c))
    (hk : ∀ i u, supp (K i) u ∈ Icc a b) (hl : ∀ u, supp L u ∈ Icc a b)
    (hs : ∀ i, WeakSolution (ν i) (p i) (K i) (γ i)) :
    WeakSolution μ ϕ L c := by
  intro ψ
  have hf := inv_comp hab hp hc hu (supp_cont.continuousAt.tendsto.comp hK) hk hl
  have hi := Approx.weak_integral μ ν hw ((tendsto_const_nhds (x := ψ)).mul hf)
  apply tendsto_nhds_unique ((continuous_integral_areaMeasure n ψ).continuousAt.tendsto.comp hK)
  exact (hg.mul hi).congr' (Eventually.of_forall fun i => (hs i ψ).symm)

structure Size (G : Symmetry n) (a b w v : ℝ) (K : Body n) : Prop where
  origin : (0 : Ambient n) ∈ K
  support : ∀ u, supp K u ∈ Icc a b
  width : ∀ u, w ≤ Orlicz.width K u
  volume : v ≤ vol K
  invariant : Invariant G (supp K)

variable {a b w v l r : ℝ} {G : Symmetry n}

theorem size_limit {K : ℕ → Body n} {L : Body n} (ht : Tendsto K atTop (𝓝 L))
    (h : ∀ᶠ i in atTop, Size G a b w v (K i)) : Size G a b w v L := by
  have hc (u) : Tendsto (fun i => supp (K i) u) atTop (𝓝 (supp L u)) :=
    (continuous_eval_const u).continuousAt.tendsto.comp (supp_cont.continuousAt.tendsto.comp ht)
  exact ⟨zero_limit ht (h.mono fun _ hi => hi.origin),
    fun u => isClosed_Icc.mem_of_tendsto (hc u) (h.mono fun _ hi => hi.support u),
    fun u => ge_of_tendsto ((hc u).add (hc (opposite u))) (h.mono fun _ hi => hi.width u),
    ge_of_tendsto (Convex.continuous_volumeReal_convexBody.continuousAt.tendsto.comp ht)
      (h.mono fun _ hi => hi.volume),
    fun g hg u => tendsto_nhds_unique ((hc (g u)).congr' (h.mono fun _ hi => hi.invariant g hg u)) (hc u)⟩

/-- Blaschke selection followed by the two integral limits on page 19. -/
theorem selection {ν : ℕ → Measure (Directions n)} [∀ i, IsFiniteMeasure (ν i)]
    [IsFiniteMeasure μ] {p : ℕ → ℝ → ℝ} (hb : 0 < b) (hab : a ≤ b)
    (hc : ContinuousOn (fun s => 1 / ϕ s) (Icc a b))
    (hu : TendstoUniformlyOn (fun i s => 1 / p i s) (fun s => 1 / ϕ s) atTop (Icc a b))
    (hw : Weak ν μ)
    (h : ∀ᶠ i in atTop, ContinuousOn (fun s => 1 / p i s) (Icc a b) ∧
      ∃ (K : Body n) (γ : ℝ), Size G a b w v K ∧ γ ∈ Icc l r ∧ WeakSolution (ν i) (p i) K γ) :
    ∃ (L : Body n) (c : ℝ), Size G a b w v L ∧ c ∈ Icc l r ∧ WeakSolution μ ϕ L c := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  let m := fun i : ℕ => i + N
  have hm : Tendsto m atTop atTop := tendsto_atTop_mono (fun _ => Nat.le_add_right _ _) tendsto_id
  choose K γ hK hg hs using fun i => (hN (m i) (Nat.le_add_left _ _)).2
  obtain ⟨L,j,hj,hL⟩ := blaschke_selection (K := K) hb.le
    (fun i => norm_le_of_supp_le hb.le (fun u => ((hK i).support u).2))
  obtain ⟨c,hc',k,hk,hc''⟩ := isCompact_Icc.tendsto_subseq (x := γ ∘ j) (fun i => hg (j i))
  have hi := (hm.comp hj.tendsto_atTop).comp hk.tendsto_atTop
  have ht := hL.comp hk.tendsto_atTop
  have hl := size_limit ht (Eventually.of_forall fun i => hK (j (k i)))
  refine ⟨L,c,hl,hc',?_⟩
  exact weak_limit (p := fun i => p (m (j (k i)))) (ν := fun i => ν (m (j (k i)))) hab
    (fun _ => (hN _ (Nat.le_add_left _ _)).1) hc (hu.comp_tendsto hi)
    (fun ψ => (hw ψ).comp hi) ht hc'' (fun i => (hK _).support) hl.support (fun i => hs _)

end Orlicz
