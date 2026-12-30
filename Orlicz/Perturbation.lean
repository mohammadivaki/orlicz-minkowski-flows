import Orlicz.Normalized
import Orlicz.ApproxSpeed
noncomputable section
open Set Filter Topology MeasureTheory ConvexBody
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
namespace Orlicz
variable {n : ℕ}
variable {ϕ Φ : ℝ → ℝ} {μ : Measure (Directions n)} {f : Profile n}
open Approx
variable [IsFiniteMeasure μ] {G : Symmetry n} {a b w v : ℝ}

def radiusBound (μ : Measure (Directions n)) (ϕ : ℝ → ℝ) :=
  2 / minGauge (primitive ϕ) μ hat

def widthBound (n : ℕ) (b : ℝ) := unitVolume n / (2*b)^n

theorem widthBound_pos (hb : 0 < b) : 0 < widthBound n b :=
  div_pos (unitVolume_pos n) (by positivity)

theorem hat_nonneg (v u : Directions n) : 0 ≤ hat v u := le_max_left _ _

theorem radius_pos (A : Law ϕ) (hm : Spanning μ) : 0 < radiusBound μ ϕ := by
  let _ := directions_nonempty n
  exact div_pos (by norm_num) (minGauge_pos _ A.cont_primitive A.mono
    (by simp) A.growth μ hat hat_cont hat_nonneg hm)

theorem width_formula (A : Law ϕ) (hm : Spanning μ) :
    widthBound n (radiusBound μ ϕ) =
      (minGauge (primitive ϕ) μ hat / 4)^n * unitVolume n := by
  let _ := directions_nonempty n
  have hp := minGauge_pos _ A.cont_primitive A.mono (by simp) A.growth μ hat hat_cont hat_nonneg hm
  unfold widthBound radiusBound
  rw [div_eq_mul_inv,← inv_pow,show (2 * (2 / minGauge (primitive ϕ) μ hat))⁻¹ =
    minGauge (primitive ϕ) μ hat / 4 by field_simp; ring, mul_comm]

theorem family_nonneg (h : Profile n) (hh : h ∈ supp '' Family n a b) :
    ∀ x, 0 ≤ h x := by
  obtain ⟨K,hK,rfl⟩ := hh
  exact fun u => (hK.1 u).1

theorem width_estimate {K : Body n} (hs : Size G a b w v K) (u) : width K u ≤ 2*b :=
  (add_le_add (hs.support u).2 (hs.support (opposite u)).2).trans_eq (two_mul _).symm

/-- Proposition 4.6. For each fixed ε the barrier for the minimum
may depend on ε. The width and multiplier bounds are uniform in ε. -/
theorem proposition_4_6 (hn : 0 < n) (d : Datum f μ)
    (P : Speed ϕ) (A : Assumption ϕ) (hG : Orthogonal G) (hf : Invariant G f) :
    let b := radiusBound μ ϕ
    ∃ l L : ℝ, 0 < l ∧ 0 < L ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ),
      ∃ (M : Surface n) (γ : ℝ), Size G 0 b (widthBound n b) (unitVolume n) M.K ∧
        γ ∈ Icc l L ∧ Stationary f (perturbed n ϕ ε) M γ ∧ γ = zeta μ (perturbed n ϕ ε) M := by
  intro b
  let _ := directions_nonempty n
  have hb : 0 < b := radius_pos A.law d.spanning
  have hw : 0 < widthBound n b := widthBound_pos hb
  have hv := unitVolume_pos n
  let K := supp '' Family n (widthBound n b) b
  obtain ⟨l,L,hl,hL,hi⟩ := lemma45_fixed n hn A μ K ((compact_family hb.le).image supp_cont)
    family_nonneg (family_positive hw d.spanning)
  let c := ((n:ℝ)+1) * unitVolume n / L
  let C := ((n:ℝ)+1) * (2*b)^(n+1) / l
  have h₀ : 0 < c := by unfold c; positivity
  have h₁ : 0 < C := by unfold C; positivity
  refine ⟨c,C,h₀,h₁,?_⟩
  filter_upwards [self_mem_nhdsWithin,hi,radius_bound n hn A μ hat hat_cont hat_nonneg d.spanning]
    with ε he hI hr
  let p := perturbed n ϕ ε
  have hP : Speed p := perturbed_speed n A P he
  have hF : Primitive p (energy n ϕ ε) 1 :=
    fun z hz => by rw [one_mul]; exact energy_deriv n A he hz
  obtain ⟨X,hX,N,_,⟨H⟩,hInv,hcont⟩ := Nonlocal.evolve hn (sphere n) d hP hF hG hf (sphere_inv G)
  have heq (t) (ht : t ∈ X.D) := (Path.lemma_3_2 H d hP N).2 t ht
  have hvol (t) (ht : t ∈ X.D) : unitVolume n ≤ X.V t := by
    simpa only [Path.V, hX, unitVolume] using (heq t ht).2
  have hu (t) (ht : t ∈ X.D) : ∀ u, X.h t u ≤ b := by
    have hE := (heq t ht).1
    unfold Path.E at hE
    rw [hX, sphere_entropy] at hE
    apply supp_le_of_norm
    intro x hx
    by_cases h0 : x = 0
    · simpa [h0] using hb.le
    exact hr _ (dir x h0) _ (X.h t).continuous (norm_pos_iff.mpr h0)
      (support_segment (fun u => ((X.M t).pos u).le) hx h0) hE.le
  have hs (t) (ht : t ∈ X.D) : Size G 0 b (widthBound n b) (unitVolume n) (X.M t).K :=
    ⟨interior_subset (X.M t).origin,fun u => ⟨((X.M t).pos u).le,hu t ht u⟩,
      bound_width hb (hu t ht) (hvol t ht),hvol t ht,hInv t ht⟩
  have hη (t) (ht : t ∈ X.D) : X.η t ∈ Icc c C :=
    ratio_bounds hb hv hl (hu t ht) (hvol t ht)
      (hI (X.h t) ⟨(X.M t).K,⟨(hs t ht).support,(hs t ht).width⟩,rfl⟩) (N t ht)
  obtain ⟨a,ha,ha'⟩ := H.lower (fun t ht => (hη t ht).2) (Path.perturbed_barrier d he C)
  have B := Path.join_bounds ha hb h₀ (fun t ht u => ⟨ha' t ht u,hu t ht u⟩) hη
  obtain ⟨_,M,γ,hM⟩ := Path.normalized_limit H d hP N hcont B
  exact ⟨M,γ,hM.size hs,hM.multiplier hη,hM.2.1,hM.zeta_eq d hP⟩

def Solvable (μ : Measure (Directions n)) (ϕ : ℝ → ℝ) (G : Symmetry n) (a b : ℝ) :=
  ∃ (K : Body n) (γ : ℝ), Size G a b (widthBound n b) (unitVolume n) K ∧
    0 < γ ∧ WeakSolution μ ϕ K γ

theorem corollary_4_7 (hn : 0 < n) (d : Datum f μ)
    (P : Speed ϕ) (A : Assumption ϕ) (hG : Orthogonal G) (hf : Invariant G f) :
    Solvable μ ϕ G 0 (radiusBound μ ϕ) := by
  have hb := radius_pos A.law d.spanning
  obtain ⟨l,L,hl,_,h⟩ := proposition_4_6 hn d P A hG hf
  let e (i : ℕ) := 1 / ((i:ℝ)+1)
  have he : Tendsto e atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun i => show 0 < 1 / ((i:ℝ)+1) by positivity⟩
  obtain ⟨K,c,hK,hc,hc'⟩ := selection (ν := fun _ => μ) (p := fun i => perturbed n ϕ (e i))
    (G := G) (w := widthBound n (radiusBound μ ϕ)) (v := unitVolume n) (l := l) (r := L)
    hb hb.le (A.inv_cont.mono Icc_subset_Ici_self)
    (((lemma43_inv n hn A).comp_tendsto he).mono Icc_subset_Ici_self)
    (fun _ => tendsto_const_nhds) (by
      filter_upwards [he.eventually h] with i hi
      have hp : 0 < e i := by unfold e; positivity
      obtain ⟨M,γ,hM,hγ,hs,_⟩ := hi
      exact ⟨(perturbed_inv_cont n A hp).mono Icc_subset_Ici_self,
        M.K,γ,hM,hγ,hs.weak d (perturbed_speed n A P hp)⟩)
  exact ⟨K,c,hK,hl.trans_le hc.1,hc'⟩
end Orlicz
