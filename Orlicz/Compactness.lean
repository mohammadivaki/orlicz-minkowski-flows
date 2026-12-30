import Orlicz.Motion
import Orlicz.Selection
import Orlicz.Box
noncomputable section
open Set Filter Topology MeasureTheory ConvexBody
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
namespace Orlicz
variable {n : ℕ}
variable {ϕ Φ : ℝ → ℝ} {μ : Measure (Directions n)} {f : Profile n}


theorem small_derivative {g d : ℝ → ℝ} (hd : ∀ t ∈ Ici (0:ℝ), HasDerivWithinAt g (d t) (Ici 0) t)
    (hp : ∀ t ∈ Ici (0:ℝ), 0 ≤ d t) {C : ℝ} (hb : ∀ t ∈ Ici (0:ℝ), g t ≤ C) :
    ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧ (∀ i, 0 ≤ t i) ∧ Tendsto (d ∘ t) atTop (𝓝 0) := by
  have hm := Path.monotone (convex_Ici _) hd hp
  have h (i : ℕ) : ∃ t : ℝ, (i:ℝ) ≤ t ∧ d t ≤ (C - g 0) / ((i:ℝ)+1) := by
    let a : ℝ := i
    have ha : 0 ≤ a := Nat.cast_nonneg _
    have hl : a < a + (a+1) := by linarith
    have hsub : Icc a (a+(a+1)) ⊆ Ici 0 := fun _ ht => ha.trans ht.1
    obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope g d hl
      (fun z hz => (hd z (hsub hz)).continuousWithinAt.mono hsub)
      (fun z hz => (hd z (hsub (Ioo_subset_Icc_self hz))).hasDerivAt
        (Ici_mem_nhds (ha.trans_lt hz.1)))
    refine ⟨t,ht.1.le,?_⟩
    rw [he,add_sub_cancel_left]
    exact div_le_div_of_nonneg_right
      (sub_le_sub (hb _ (ha.trans hl.le)) (hm (mem_Ici.mpr le_rfl) ha ha)) (by linarith)
  choose t ht hl using h
  have hh (i : ℕ) : 0 ≤ t i := (Nat.cast_nonneg i).trans (ht i)
  refine ⟨t,tendsto_atTop_mono ht tendsto_natCast_atTop_atTop,hh,?_⟩
  apply squeeze_zero (fun i => hp _ (hh i)) hl
  simpa only [mul_zero, mul_one_div] using
    (tendsto_const_nhds (x := C-g 0)).mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

theorem vol_upper {b : ℝ} (hb : 0 < b) {K : Body n} (hu : ∀ u, supp K u ≤ b) :
    vol K ≤ (2*b)^(n+1) := by
  obtain ⟨u⟩ := directions_nonempty n
  apply (box K hb hu u).trans
  rw [pow_succ',two_mul b]
  exact mul_le_mul_of_nonneg_right (add_le_add (hu u) (hu _)) (by positivity)

theorem bounds_of_compact {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {g : ℝ → ℝ}
    (hc : ContinuousOn g (Ioi 0)) (hp : ∀ s, 0 < s → 0 < g s) :
    ∃ l L : ℝ, 0 < l ∧ 0 < L ∧ ∀ t ∈ Icc a b, g t ∈ Icc l L := by
  have h : ContinuousOn g (Icc a b) := hc.mono (fun _ hx => ha.trans_le hx.1)
  obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab) h
  obtain ⟨y,hy,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) h
  exact ⟨g x,g y,hp x (ha.trans_le hx.1),hp y (ha.trans_le hy.1),
    fun _ ht => ⟨hmin ht,hmax ht⟩⟩

namespace Path
variable {X : Path n} {s : ℝ}

theorem join_bounds {a b l L : ℝ} (ha : 0 < a) (hb : 0 < b) (hl : 0 < l)
    (hh : ∀ t ∈ X.D, ∀ u, X.h t u ∈ Icc a b)
    (he : ∀ t ∈ X.D, X.η t ∈ Icc l L) : X.Controlled :=
  ⟨min a l,max b L,lt_min ha hl,hb.trans_le (le_max_left _ _),fun x =>
    ⟨Icc_subset_Icc (min_le_left _ _) (le_max_left _ _) (hh _ x.1.prop x.2),
      Icc_subset_Icc (min_le_right _ _) (le_max_right _ _) (he _ x.1.prop)⟩⟩

theorem bounds_zeta {a b l L : ℝ} (ha : 0 < a) (hb : 0 < b) (hl : 0 < l)
    (hL : 0 < L) (N : X.Normalized μ ϕ)
    (hh : ∀ t ∈ X.D, ∀ u, X.h t u ∈ Icc a b)
    (hv : ∀ t ∈ X.D, X.V 0 ≤ X.V t) (hm : ∀ t ∈ X.D, moment μ ϕ (X.M t) ∈ Icc l L) :
    X.Controlled := by
  have hv₀ := volume_positive (X.M 0)
  apply join_bounds (l := ((n:ℝ)+1)*X.V 0 / L) (L := ((n:ℝ)+1)*(2*b)^(n+1) / l)
    ha hb (div_pos (mul_pos (by positivity) hv₀) hL) hh
  intro t ht
  rw [N t ht,zeta]
  have h := hm t ht
  exact ⟨div_le_div₀ (mul_nonneg (by positivity) (volume_positive (X.M t)).le)
      (mul_le_mul_of_nonneg_left (hv t ht) (by positivity)) (hl.trans_le h.1) h.2,
    div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (vol_upper hb (fun u => (hh t ht u).2)) (by positivity))
      hl h.1⟩

variable [IsFiniteMeasure μ]

theorem normalized_control (H : X.Motion μ f ϕ Φ s) (d : Datum f μ) (P : Speed ϕ)
    (N : X.Normalized μ ϕ) (hs : ∀ t ∈ X.D, OriginSymmetric (X.M t).K)
    {b : ℝ} (hb : 0 < b) (h : ∀ t ∈ X.D, ∀ u, X.h t u ≤ b) : X.Controlled := by
  have hv (t) (ht : t ∈ X.D) := ((lemma_3_2 H d P N).2 t ht).2
  let a := X.V 0 / (2*(2*b)^n)
  have ha : 0 < a := div_pos (volume_positive _) (by positivity)
  have hh (t) (ht : t ∈ X.D) (u) : X.h t u ∈ Icc a b := by
    have hle := (hv t ht).trans (box _ hb (h t ht) u)
    rw [width, hs t ht u] at hle
    exact ⟨(div_le_iff₀ (by positivity : 0 < 2*(2*b)^n)).mpr (by
      convert hle using 1
      unfold Path.h Surface.h
      ring), h t ht u⟩
  obtain ⟨u⟩ := directions_nonempty n
  obtain ⟨l,L,hl,hL,hm⟩ := bounds_of_compact ha ((hh 0 X.start u).1.trans (hh 0 X.start u).2)
    (g := fun z => z / ϕ z)
    (continuousOn_id.div P.smooth.continuousOn (fun z hz => (P.pos _ hz).ne'))
    (fun z hz => div_pos hz (P.pos _ hz))
  let _ := d.openPos
  have hμ : 0 < μ.real univ :=
    ENNReal.toReal_pos (isOpen_univ.measure_pos μ ⟨u,mem_univ _⟩).ne' (measure_ne_top μ _)
  apply bounds_zeta ha hb (mul_pos hμ hl) (mul_pos hμ hL) N hh hv
  intro t ht
  have hi : Integrable (fun u => X.h t u / ϕ (X.h t u)) μ :=
    cint ((X.h t).continuous.div (P.comp (X.M t)) (fun u => (P.pos _ ((X.M t).pos u)).ne'))
  constructor
  · simpa only [moment,Path.h,integral_const,smul_eq_mul] using
      integral_mono (integrable_const l) hi (fun u => (hm _ (hh t ht u)).1)
  · simpa only [moment,Path.h,integral_const,smul_eq_mul] using
      integral_mono hi (integrable_const L) (fun u => (hm _ (hh t ht u)).2)
end Path
end Orlicz
