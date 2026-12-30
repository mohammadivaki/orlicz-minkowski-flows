import Orlicz.Measures
import Orlicz.Caps
noncomputable section
open Set Filter Topology MeasureTheory ConvexBody
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
namespace Orlicz
variable {n : ℕ}
variable {ϕ Φ : ℝ → ℝ} {μ : Measure (Directions n)} {f : Profile n}
open Approx
variable [IsFiniteMeasure μ] {G : Symmetry n} {a b w v : ℝ}

def FullSpan (μ : Measure (Directions n)) := ∀ v, 0 < μ {u | 0 < segment v u}
def EvenMeasure (μ : Measure (Directions n)) := MeasureInvariant {opposite} μ
def innerBound (n : ℕ) (b : ℝ) := widthBound n b / 2

theorem inner_pos (hb : 0 < b) : 0 < innerBound n b := half_pos (widthBound_pos hb)

theorem segment_nonneg (v u : Directions n) : 0 ≤ segment v u := abs_nonneg _

omit [IsFiniteMeasure μ] in
theorem segment_pos (d : Datum f μ) (v) : 0 < μ {u | 0 < segment v u} := by
  let _ := d.openPos
  apply (isOpen_lt continuous_const (segment v).continuous).measure_pos μ
  exact ⟨v,by simp [segment]⟩

theorem mass_pos (hm : FullSpan μ) : 0 < μ.real univ := by
  obtain ⟨v⟩ := directions_nonempty n
  exact ENNReal.toReal_pos ((hm v).trans_le (measure_mono (subset_univ _))).ne'
    (measure_ne_top μ _)

omit [IsFiniteMeasure μ] in
theorem inner_le (h : Solvable μ ϕ G a b) : a ≤ b := by
  obtain ⟨K,_,H,_⟩ := h
  obtain ⟨u⟩ := directions_nonempty n
  exact (H.support u).1.trans (H.support u).2

omit [IsFiniteMeasure μ] in
theorem even_enlarge {c : ℝ} (hc : 0 < c) (h : c ≤ b)
    (s : Solvable μ ϕ G (innerBound n c) c) : Solvable μ ϕ G (innerBound n b) b :=
  s.enlarge hc h (div_le_div_of_nonneg_right (widthBound_anti hc h) (by norm_num))

/-- The normalized flow from the sphere in the even case. -/
theorem even_sphere (hn : 0 < n) (d : Datum f μ) (P : Speed ϕ)
    (A : Law ϕ) (hf : Invariant {opposite} f) :
    let b := 1 / minGauge (primitive ϕ) μ segment
    Solvable μ ϕ {opposite} (innerBound n b) b := by
  intro b
  let _ := directions_nonempty n
  have hg := minGauge_pos _ A.cont_primitive A.mono (by simp) A.growth μ segment segment_cont
    segment_nonneg (segment_pos d)
  have hb : 0 < b := one_div_pos.mpr hg
  obtain ⟨X,hX,N,_,⟨H⟩,hInv,C⟩ := Nonlocal.evolve hn (sphere n) d P A.primitive_eq orthogonal_opposite hf (sphere_inv _)
  have hs (t) (ht : t ∈ X.D) : OriginSymmetric (X.M t).K := even_iff.mp (hInv t ht)
  have he (t) (ht : t ∈ X.D) := (Path.lemma_3_2 H d P N).2 t ht
  have hv (t) (ht : t ∈ X.D) : unitVolume n ≤ X.V t := by
    simpa only [Path.V, hX, unitVolume] using (he t ht).2
  have hu (t) (ht : t ∈ X.D) : ∀ u, X.h t u ≤ b := by
    have hE := (he t ht).1
    unfold Path.E at hE
    rw [hX,sphere_entropy] at hE
    apply supp_le_of_norm
    intro x hx
    by_cases h0 : x = 0
    · simpa [h0] using hb.le
    exact radius_bound_of_energy _ A.cont_primitive A.mono μ segment segment_nonneg hg
      _ (dir x h0) _ (X.h t).continuous (norm_pos_iff.mpr h0) (support_diameter (hs t ht) hx h0) hE.le
  have B := Path.normalized_control H d P N hs hb hu
  obtain ⟨_,L,γ,hL⟩ := Path.normalized_limit H d P N C B
  refine ⟨L.K,γ,hL.size ?_,hL.1,hL.2.1.weak d P⟩
  intro t ht
  have hw := bound_width hb (hu t ht) (hv t ht)
  refine ⟨interior_subset (X.M t).origin,fun u => ⟨?_, hu t ht u⟩,hw,hv t ht,hInv t ht⟩
  have hh := hw u
  rw [width,hs t ht u] at hh
  unfold innerBound widthBound
  linarith

omit [IsFiniteMeasure μ] in
theorem LawInv (A : Law ϕ) (ha : 0 < a) : ContinuousOn (fun s => 1 / ϕ s) (Icc a b) :=
  continuousOn_const.div (A.cont.mono (fun _ hx => ha.trans_le hx.1))
    (fun s hs => (A.pos s (ha.trans_le hs.1)).ne')

theorem moments_even (A : Law ϕ) (ha : 0 < a) (hab : a ≤ b)
    (ν : ℕ → Measure (Directions n)) [∀ i, IsFiniteMeasure (ν i)]
    (hw : Weak ν μ) (hm : FullSpan μ) :
    ∃ l L : ℝ, 0 < l ∧ 0 < L ∧ ∀ᶠ i in atTop, ∀ K : Body n, (∀ u, supp K u ∈ Icc a b) →
      (∫ u, supp K u / ϕ (supp K u) ∂ν i) ∈ Icc l L := by
  obtain ⟨l,L,hl,hL,h⟩ := bounds_of_compact ha hab (g := fun z => z / ϕ z)
    (continuousOn_id.div A.cont fun s hs => (A.pos _ hs).ne') (fun _ hs => div_pos hs (A.pos _ hs))
  have hμ := mass_pos hm
  have ht := weak_mass μ ν hw
  refine ⟨μ.real univ/2*l,(μ.real univ+1)*L,by positivity,by positivity,?_⟩
  filter_upwards [ht.eventually (lt_mem_nhds (half_lt_self hμ)),
    ht.eventually (gt_mem_nhds (lt_add_one _))] with i hi hi' K hK
  have hj : Integrable (fun u => supp K u / ϕ (supp K u)) (ν i) :=
    cint ((supp K).continuous.div (A.cont.comp_continuous (supp K).continuous
      (fun u => ha.trans_le (hK u).1)) fun u => (A.pos _ (ha.trans_le (hK u).1)).ne')
  constructor
  · apply (mul_le_mul_of_nonneg_right hi.le hl.le).trans
    simpa only [integral_const,smul_eq_mul] using
      integral_mono (integrable_const l) hj (fun u => (h _ (hK u)).1)
  · apply le_trans _ (mul_le_mul_of_nonneg_right hi'.le hL.le)
    simpa only [integral_const,smul_eq_mul] using
      integral_mono hj (integrable_const L) (fun u => (h _ (hK u)).2)

theorem smooth_even (hn : 0 < n) (A : Law ϕ) (P : Speed ϕ)
    (hμ : FullSpan μ) (hm : EvenMeasure μ) :
    let b := 2 / minGauge (primitive ϕ) μ segment
    Solvable μ ϕ {opposite} (innerBound n b) b := by
  intro b
  let _ := directions_nonempty n
  obtain ⟨f,ν,hν,hf,hw⟩ := smooth_approximation μ _ orthogonal_opposite hm
  obtain ⟨hδ,hg⟩ := eq412 _ A.cont_primitive A.mono (by simp) A.growth
    μ segment segment_cont segment_nonneg hμ ν hw
  have hb : 0 < b := div_pos (by norm_num) (by linarith)
  have hs : ∀ᶠ i in atTop, Solvable (ν i) ϕ {opposite} (innerBound n b) b := by
    filter_upwards [hg] with i hi
    have hu : 1 / minGauge (primitive ϕ) (ν i) segment ≤ b := by
      apply (one_div_le_one_div_of_le hδ hi).trans
      unfold b
      rw [div_div_eq_mul_div,one_mul]
    exact even_enlarge (one_div_pos.mpr (hδ.trans_le hi)) hu
      (even_sphere hn (hf i).1 P A (hf i).2)
  obtain ⟨_,hs'⟩ := hs.exists
  have ha := inner_pos (n := n) hb
  obtain ⟨l,L,hl,hL,h⟩ := moments_even A ha (inner_le hs') ν hw hμ
  exact measure_passage hb (inner_le hs') hw (LawInv A ha) hs hl hL
    (h.mono fun _ hi K hK => hi K hK.support)

/-- The weak equation in the orientation of (1.1). -/
def Weighted (μ : Measure (Directions n)) (ϕ : ℝ → ℝ) (K : Body n) (γ : ℝ) :=
  ∀ ψ : Profile n, (∫ u, ψ u * ϕ (supp K u) ∂areaMeasure n K) = γ * ∫ u, ψ u ∂μ

omit [IsFiniteMeasure μ] in
theorem WeakSolution.weighted {K : Body n} {γ : ℝ} (h : WeakSolution μ ϕ K γ)
    (A : Law ϕ) (hp : ∀ u, 0 < supp K u) : Weighted μ ϕ K γ := by
  intro ψ
  let F : Profile n := ⟨fun u => ψ u * ϕ (supp K u), ψ.continuous.mul
    (A.cont.comp_continuous (supp K).continuous hp)⟩
  apply (h F).trans
  congr 1
  apply integral_congr_ae
  refine ae_of_all _ fun u => ?_
  have h₀ := (A.pos _ (hp u)).ne'
  change ψ u * ϕ (supp K u) * (1 / ϕ (supp K u)) = ψ u
  field_simp

theorem theorem_2_6 (hn : 0 < n) (A : Law ϕ) (hμ : FullSpan μ)
    (hm : EvenMeasure μ) :
    ∃ (K : Body n) (γ : ℝ), Admissible K ∧ OriginSymmetric K ∧
      (∀ u, 0 < supp K u) ∧ 0 < γ ∧ Weighted μ ϕ K γ := by
  let _ := directions_nonempty n
  obtain ⟨p,hp,hu,hle,ht⟩ := A.approximation
  obtain ⟨hg,hg'⟩ := minGauge_eventually A (fun i => (hp i).2) hle ht
    μ segment segment_cont segment_nonneg hμ
  let b := 2 / (minGauge (primitive ϕ) μ segment / 2)
  have hb : 0 < b := div_pos (by norm_num) (half_pos hg)
  have hs : ∀ᶠ i in atTop, Solvable μ (p i) {opposite} (innerBound n b) b := by
    filter_upwards [hg'] with i hi
    exact even_enlarge (div_pos (by norm_num) ((half_pos hg).trans_le hi))
      (div_le_div_of_nonneg_left (by norm_num) (half_pos hg) hi)
      (smooth_even hn (hp i).2 (hp i).1 hμ hm)
  obtain ⟨_,hs'⟩ := hs.exists
  have ha := inner_pos (n := n) hb
  have hab := inner_le hs'
  obtain ⟨K,c,H,hc,he⟩ := speed_passage hb hab (LawInv A ha) (fun i => LawInv (hp i).2 ha)
    (hu.mono fun _ hx => ha.le.trans hx.1) hs (by
      intro L hL
      have hh (u) := ha.trans_le (hL.support u).1
      have hj : Integrable (fun u => supp L u / ϕ (supp L u)) μ :=
        cint ((supp L).continuous.div (A.cont.comp_continuous (supp L).continuous hh)
          (fun u => (A.pos _ (hh u)).ne'))
      have h₀ (u) := div_pos (hh u) (A.pos _ (hh u))
      apply (integral_pos_iff_support_of_nonneg (fun u => (h₀ u).le) hj).mpr
      obtain ⟨v⟩ := directions_nonempty n
      exact (hμ v).trans_le (measure_mono fun u _ => (h₀ u).ne'))
  have h₀ (u) := ha.trans_le (H.support u).1
  exact ⟨K,c,⟨H.origin,interior_of_volume ((unitVolume_pos n).trans_le H.volume)⟩,
    even_iff.mp H.invariant,h₀,hc,he.weighted A h₀⟩
end Orlicz
