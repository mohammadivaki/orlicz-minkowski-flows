import Orlicz.Approx
import Orlicz.Area
import ChristoffelMinkowski.ZhangTraceRotate
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

/-!
# Smooth spherical bumps for Section 4.3

The normalized bump centered at y is supported in the closed ball of radius r.
Its normalization is independent of the center by orthogonal invariance of area.
-/

noncomputable section
namespace Orlicz.Approx

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

variable {n : ℕ}

def Orthogonal (G : Symmetry n) :=
  ∀ g ∈ G, ∃ R : Ambient n ≃ₗᵢ[ℝ] Ambient n, g = (Newton.sphereIso R : Directions n → Directions n)

theorem orthogonal_opposite : Orthogonal ({opposite} : Symmetry n) := by
  intro g hg
  exact ⟨LinearIsometryEquiv.neg ℝ, (mem_singleton_iff.mp hg).trans rfl⟩

def bump (r : ℝ) (x y : Ambient n) :=
  Real.smoothTransition (1 - ‖x - y‖ ^ 2 / r ^ 2)

theorem bump_smooth (r : ℝ) : ContDiff ℝ ∞ (fun z : Ambient n × Ambient n => bump r z.1 z.2) := by
  exact Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (((contDiff_fst.sub contDiff_snd).norm_sq ℝ).div_const (r ^ 2)))

theorem bump_nonneg (r : ℝ) (x y : Ambient n) : 0 ≤ bump r x y :=
  Real.smoothTransition.nonneg _

theorem bump_self (r : ℝ) (x : Ambient n) : bump r x x = 1 := by
  simp [bump]

theorem bump_zero {r : ℝ} (hr : 0 < r) {x y : Directions n} (hd : r ≤ dist x y) :
    bump r x.val y.val = 0 := by
  change r ≤ dist x.val y.val at hd
  rw [dist_eq_norm] at hd
  exact Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr
    ((le_div_iff₀ (sq_pos_of_pos hr)).mpr (by nlinarith)))

theorem bump_map (r : ℝ) (R : Ambient n ≃ₗᵢ[ℝ] Ambient n) (x y : Ambient n) :
    bump r (R x) (R y) = bump r x y := by
  rw [bump, ← map_sub, R.norm_map, bump]

theorem bump_cont (r : ℝ) (y : Directions n) :
    Continuous (fun x : Directions n => bump r x.val y.val) :=
  Real.smoothTransition.continuous.comp
    (continuous_const.sub (((continuous_subtypeVal.sub continuous_const).norm.pow 2).div_const _))

def mass (r : ℝ) (y : Directions n) := ∫ x : Directions n, bump r x.val y.val ∂area n

theorem mass_pos (r : ℝ) (y : Directions n) : 0 < mass r y :=
  (bump_cont r y).integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := y)
    (HasCompactSupport.of_compactSpace _) (fun x => bump_nonneg _ _ _)
    (by rw [bump_self]; exact one_ne_zero)

theorem mass_eq (r : ℝ) (y z : Directions n) : mass r y = mass r z := by
  obtain ⟨R, hR, _⟩ := Zhang.Trace.rotation y z
  have he := (Newton.sphereIso_preserving R).integral_comp
    (Newton.sphereIso R).measurableEmbedding (fun x => bump r x.val z.val)
  change (∫ x : Directions n, bump r (R x.val) z.val ∂area n) = mass r z at he
  simp_rw [← hR, bump_map] at he
  exact he

def kernel (r : ℝ) (x y : Directions n) := bump r x.val y.val / mass r y

theorem kernel_cont (r : ℝ) :
    Continuous (fun p : Directions n × Directions n => kernel r p.1 p.2) := by
  obtain ⟨u⟩ := directions_nonempty n
  have he : (fun p : Directions n × Directions n => kernel r p.1 p.2) =
      fun p : Directions n × Directions n => bump r p.1.val p.2.val / mass r u := by
    funext p
    rw [kernel, mass_eq r p.2 u]
  rw [he]
  exact ((bump_smooth r).continuous.comp ((continuous_subtypeVal.comp continuous_fst).prodMk
    (continuous_subtypeVal.comp continuous_snd))).div_const _

theorem kernel_mass (r : ℝ) (y : Directions n) : (∫ x, kernel r x y ∂area n) = 1 := by
  unfold kernel
  rw [integral_div]
  exact div_self (mass_pos r y).ne'

theorem kernel_nonneg (r : ℝ) (x y : Directions n) : 0 ≤ kernel r x y :=
  div_nonneg (bump_nonneg _ _ _) (mass_pos _ _).le

theorem kernel_map (r : ℝ) (R : Ambient n ≃ₗᵢ[ℝ] Ambient n) (x y : Directions n) :
    kernel r (Newton.sphereIso R x) (Newton.sphereIso R y) = kernel r x y := by
  change bump r (R x.val) (R y.val) / _ = _
  rw [bump_map, mass_eq r (Newton.sphereIso R y) y]
  rfl

variable (μ : Measure (Directions n)) [IsFiniteMeasure μ]

/-- Add r to make the smoothed density strictly positive. -/
def smoothDensity (r : ℝ) (x : Directions n) := r + ∫ y, kernel r x y ∂μ

omit [IsFiniteMeasure μ] in
theorem smoothDensity_pos {r : ℝ} (hr : 0 < r) (x : Directions n) :
    0 < smoothDensity μ r x :=
  add_pos_of_pos_of_nonneg hr (integral_nonneg (fun _ => kernel_nonneg _ _ _))

set_option maxHeartbeats 800000 in
theorem integrated_smooth (r : ℝ) :
    ContDiff ℝ ∞ (fun z : Ambient n => ∫ y : Directions n, bump r z y.val ∂μ) := by
  have H := TauCeti.contDiffOn_integral_smul_of_contDiffOn
    (μ := μ) (ι := fun y : Directions n => y.val) (U := univ)
    (integrable_const (1 : ℝ)) continuous_subtypeVal isOpen_univ
    (bump_smooth (n := n) r).contDiffOn (fun _ _ _ => mem_univ _)
  simpa only [one_smul, contDiffOn_univ] using H

set_option maxHeartbeats 600000 in
theorem smoothDensity_ext (r : ℝ) :
    ∃ F : Ambient n → ℝ, ContDiff ℝ ∞ F ∧ ∀ x : Directions n, F x.val = smoothDensity μ r x := by
  obtain ⟨u⟩ := directions_nonempty n
  let B (z : Ambient n) := ∫ y : Directions n, bump r z y.val ∂μ
  have hB : ContDiff ℝ ∞ B := integrated_smooth μ r
  refine ⟨fun z => r + B z / mass r u, contDiff_const.add (hB.div_const _), ?_⟩
  intro x
  dsimp only [B, smoothDensity]
  rw [← integral_div]
  congr 1
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  simp only [kernel, mass_eq r y u]

theorem smoothDensity_cont (r : ℝ) : Continuous (smoothDensity μ r) := by
  obtain ⟨F, hF, he⟩ := smoothDensity_ext μ r
  exact (hF.continuous.comp continuous_subtypeVal).congr he

omit [IsFiniteMeasure μ] in
theorem smoothDensity_invariant (r : ℝ) (G : Symmetry n) (hG : Orthogonal G)
    (hm : MeasureInvariant G μ) : Invariant G (smoothDensity μ r) := by
  intro g hg x
  obtain ⟨R, rfl⟩ := hG g hg
  have ht : MeasurePreserving (Newton.sphereIso R) μ μ := by
    refine ⟨(Newton.sphereIso R).continuous.measurable, Measure.ext fun s hs => ?_⟩
    rw [Measure.map_apply (Newton.sphereIso R).continuous.measurable hs, hm _ hg _ hs]
  have he := ht.integral_comp (Newton.sphereIso R).measurableEmbedding
    (kernel r (Newton.sphereIso R x))
  simp_rw [kernel_map] at he
  exact congrArg (r + ·) he.symm

def approximation (r : ℝ) (hr : 0 < r) : Profile n :=
  ⟨fun x => 1 / smoothDensity μ r x, continuous_const.div (smoothDensity_cont μ r)
    (fun x => (smoothDensity_pos μ hr x).ne')⟩

def mollified (r : ℝ) : Measure (Directions n) :=
  (area n).withDensity (fun x => ENNReal.ofReal (smoothDensity μ r x))

instance mollified_finite (r : ℝ) : IsFiniteMeasure (mollified μ r) :=
  isFiniteMeasure_withDensity_ofReal (cint (smoothDensity_cont μ r)).hasFiniteIntegral

theorem approximation_datum (r : ℝ) (hr : 0 < r) :
    Datum (approximation μ r hr) (mollified μ r) := by
  obtain ⟨F, hF, he⟩ := smoothDensity_ext μ r
  refine ⟨fun u => ?_, fun u => one_div_pos.mpr (smoothDensity_pos μ hr u), ?_⟩
  · have hn : F u.val ≠ 0 := by rw [he]; exact (smoothDensity_pos μ hr u).ne'
    refine ⟨fun z => 1 / F z, contDiffAt_const.div hF.contDiffAt hn, ?_⟩
    exact Eventually.of_forall fun y => congrArg (1 / ·) (he y)
  simp [mollified, approximation]

theorem approximation_invariant (r : ℝ) (hr : 0 < r) (G : Symmetry n) (hG : Orthogonal G)
    (hm : MeasureInvariant G μ) : Invariant G (approximation μ r hr) :=
  fun g hg x => congrArg (1 / ·) (smoothDensity_invariant μ r G hG hm g hg x)

end Orlicz.Approx
