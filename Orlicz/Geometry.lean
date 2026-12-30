import ChristoffelMinkowski.PaperSphere
import ChristoffelMinkowski.SmoothArea
import PaperLib.Geometry.Convex.MixedVolume.MinkowskiPolytope
import PaperLib.Geometry.Convex.SteinerPoint
noncomputable section
open Set Filter Topology MeasureTheory ConvexBody
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
namespace Orlicz
variable {n : ℕ}

abbrev Body (n : ℕ) := ConvexBody (Ambient n)
abbrev Profile (n : ℕ) := C(Directions n, ℝ)
abbrev vol (K : Body n) := volume.real (K : Set (Ambient n))

def supp (K : Body n) : Profile n :=
  ⟨fun u => K.innerSupportFun u.val, K.innerSupportFun_continuous.comp continuous_subtypeVal⟩

theorem supp_cont : Continuous (supp (n := n)) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro K L
  simp only [NNReal.coe_one, one_mul]
  exact (ContinuousMap.dist_le dist_nonneg).mpr fun u => by
    rw [Real.dist_eq]
    exact abs_innerSupportFun_sphere_sub_le_dist K L u

def opposite (u : Directions n) : Directions n := ⟨-u.val, by
  simpa only [Metric.mem_sphere, dist_zero_right, norm_neg] using u.prop⟩

def width (K : Body n) (u : Directions n) := supp K u + supp K (opposite u)
def OriginSymmetric (K : Body n) := ∀ u, supp K (opposite u) = supp K u
abbrev Symmetry (n : ℕ) := Set (Directions n → Directions n)
def Invariant (G : Symmetry n) (h : Directions n → ℝ) :=
  ∀ g ∈ G, ∀ u, h (g u) = h u
def MeasureInvariant (G : Symmetry n) (μ : Measure (Directions n)) :=
  ∀ g ∈ G, ∀ U, MeasurableSet U → μ (g ⁻¹' U) = μ U

def hat (v : Directions n) : Profile n :=
  ⟨fun u => max 0 ⟪v.val,u.val⟫, by fun_prop⟩
def segment (v : Directions n) : Profile n :=
  ⟨fun u => |⟪v.val,u.val⟫|, by fun_prop⟩

theorem hat_cont : Continuous (hat (n := n)) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : Directions n × Directions n => max 0 ⟪p.1.val,p.2.val⟫)
  fun_prop

theorem norm_dir (u : Directions n) : ‖u.val‖ = 1 := by
  simp

def dir (x : Ambient n) (hx : x ≠ 0) : Directions n :=
  ⟨‖x‖⁻¹ • x, by simp [norm_smul, hx]⟩

theorem dir_eq (x : Ambient n) (hx : x ≠ 0) :
    ‖x‖ • (dir x hx).val = x := smul_inv_smul₀ (norm_ne_zero_iff.mpr hx) x

theorem norm_le_of_supp_le {K : Body n} {b : ℝ} (hb : 0 ≤ b) (h : ∀ u, supp K u ≤ b)
    (x : Ambient n) (hx : x ∈ K) : ‖x‖ ≤ b := by
  by_cases ho : x = 0
  · simp [ho, hb]
  have hi := (inner_le_innerSupportFun (dir x ho).val hx).trans (h (dir x ho))
  have he : ⟪x,(dir x ho).val⟫ = ‖x‖ := by
    conv => lhs; lhs; rw [← dir_eq x ho]
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, norm_dir, one_pow, mul_one]
  rwa [he] at hi

theorem support_segment {K : Body n} (hs : ∀ u, 0 ≤ supp K u)
    {x : Ambient n} (hx : x ∈ K) (h0 : x ≠ 0) (u : Directions n) :
    ‖x‖ * hat (dir x h0) u ≤ supp K u := by
  change ‖x‖ * max 0 ⟪(dir x h0).val,u.val⟫ ≤ _
  rw [mul_max_of_nonneg _ _ (norm_nonneg _), mul_zero, ← real_inner_smul_left, dir_eq]
  exact max_le (hs _) (inner_le_innerSupportFun _ hx)

theorem support_diameter {K : Body n} (hs : OriginSymmetric K)
    {x : Ambient n} (hx : x ∈ K) (h0 : x ≠ 0) (u : Directions n) :
    ‖x‖ * segment (dir x h0) u ≤ supp K u := by
  change ‖x‖ * |⟪(dir x h0).val,u.val⟫| ≤ _
  rw [← abs_of_nonneg (norm_nonneg x), ← abs_mul, ← real_inner_smul_left, dir_eq]
  refine abs_le.mpr ⟨neg_le.mp ?_,inner_le_innerSupportFun _ hx⟩
  have hi := (inner_le_innerSupportFun (opposite u).val hx).trans_eq (hs u)
  simpa [opposite] using hi

theorem supp_le_of_norm {K : Body n} {b : ℝ}
    (h : ∀ x ∈ K, ‖x‖ ≤ b) (u : Directions n) : supp K u ≤ b := by
  apply innerSupportFun_le_iff.mpr
  intro x hx
  simpa [norm_dir] using (real_inner_le_norm x u.val).trans
    (mul_le_mul_of_nonneg_right (h x hx) (norm_nonneg _))

/-- Regular support functions in principal frames. -/
structure Surface (n : ℕ) where
  K : Body n
  origin : (0 : Ambient n) ∈ interior (K : Set (Ambient n))
  smooth : ContDiffOn ℝ ∞ K.innerSupportFun {0}ᶜ
  pos : ∀ u, 0 < supp K u
  radii : Directions n → Fin n → ℝ
  principal : ∀ u, PrincipalRadii (supp K) u (radii u)
  curvature : Profile n
  density : ∀ u, pk n (radii u) = curvature u

abbrev Surface.h (M : Surface n) := supp M.K
abbrev Surface.σ (M : Surface n) := M.curvature

theorem Surface.area (M : Surface n) :
    areaMeasure n M.K = (Spherical.area n).withDensity
      (fun u => ENNReal.ofReal (M.σ u)) := by
  have hp : Prescribed n (fun u => M.K.innerSupportFun u.val) M.σ :=
    fun u => ⟨M.radii u, M.principal u, M.density u⟩
  simpa using Introduction.areaMeasure_of_prescribed le_rfl (M.smooth.of_le (by simp)) hp

def Stationary (f : Profile n) (ϕ : ℝ → ℝ) (M : Surface n) (γ : ℝ) :=
  ∀ u, f u * ϕ (M.h u) * M.σ u = γ

def SmoothLimit {ι : Type} (l : Filter ι) (M : ι → Surface n) (L : Surface n) :=
  ∀ k : ℕ, TendstoUniformlyOn
    (fun t => iteratedFDeriv ℝ k (M t).K.innerSupportFun)
    (iteratedFDeriv ℝ k L.K.innerSupportFun) l (Metric.sphere 0 1)


def Family (n : ℕ) (a b : ℝ) : Set (Body n) :=
  {K | (∀ u, supp K u ∈ Icc 0 b) ∧ (∀ u, a ≤ width K u)}

theorem compact_family {a b : ℝ} (hb : 0 ≤ b) : IsCompact (Family n a b) := by
  have hc (u : Directions n) : Continuous (fun K : Body n => supp K u) :=
    (continuous_eval_const u).comp supp_cont
  have hclosed : IsClosed (Family n a b) := by
    simp only [Family, ofPred_and, ofPred_forall]
    exact IsClosed.inter (isClosed_iInter fun u => isClosed_Icc.preimage (hc u))
      (isClosed_iInter fun u => isClosed_le continuous_const ((hc u).add (hc _)))
  apply (isCompact_setOf_subset_of_isClosed_of_isBounded
    (Metric.isClosed_closedBall (x := (0 : Ambient n)) (ε := b))
    Metric.isBounded_closedBall).of_isClosed_subset hclosed
  intro K hK x hx
  simpa using (norm_le_of_supp_le hb (fun u => (hK.1 u).2) x hx)

def Spanning (μ : Measure (Directions n)) := ∀ v, 0 < μ {u | 0 < hat v u}

theorem family_positive {a b : ℝ} (ha : 0 < a) {μ : Measure (Directions n)}
    (hm : Spanning μ) (h : Profile n) (hh : h ∈ supp '' Family n a b) :
    0 < μ {x | 0 < h x} := by
  obtain ⟨K,hK,rfl⟩ := hh
  have hne : ∃ x ∈ K, x ≠ (0 : Ambient n) := by
    by_contra! h
    have hz (v : Directions n) : supp K v ≤ 0 := supp_le_of_norm
      (fun x hx => by simp [h x hx]) v
    obtain ⟨v⟩ := directions_nonempty n
    exact ha.not_ge ((hK.2 v).trans (add_nonpos (hz _) (hz _)))
  obtain ⟨x,hx,h0⟩ := hne
  apply lt_of_lt_of_le (hm (dir x h0)) (measure_mono ?_)
  intro u hu
  exact lt_of_lt_of_le (mul_pos (norm_pos_iff.mpr h0) hu)
    (support_segment (fun v => (hK.1 v).1) hx h0 u)
end Orlicz
