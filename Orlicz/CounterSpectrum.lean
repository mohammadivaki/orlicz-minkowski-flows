import Orlicz.CounterTimeSpace
import Orlicz.CounterTimeOperator
import PaperLib.Geometry.Convex.MixedVolume.SphericalHarmonicTrace

noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff NNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical ChristoffelMinkowski.Short
open TauCeti TauCeti.ParabolicSpaceTime
open ParabolicCurvature.Analysis
open MvPolynomial

namespace Orlicz.Counter.Time

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 750000

namespace Spectrum

abbrev S := Directions 2
abbrev Field := C(S, ℝ)
abbrev embedL := ContinuousMap.toLp 2 (area 2) ℝ (E := ℝ)
abbrev Harm := sphericalHarmonicSubmodule (Fin 3)

theorem pairing (v w : Field) : ⟪embedL v,embedL w⟫ = ∫ u, v u * w u ∂area 2 := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (area 2) v,
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (area 2) w] with u hv hw
  change ⟪(embedL v : Lp ℝ 2 (area 2)) u,(embedL w : Lp ℝ 2 (area 2)) u⟫ = _
  rw [RCLike.inner_apply,conj_trivial,show (embedL v : Lp ℝ 2 (area 2)) u = v u from hv,
    show (embedL w : Lp ℝ 2 (area 2)) u = w u from hw,mul_comm]

theorem constant {Y : Field} (hY : Y ∈ Harm 0) : ∃ c : ℝ, ∀ u, Y u = c := by
  obtain ⟨p,hp,rfl⟩ := mem_sphericalHarmonicSubmodule_iff.mp hY
  have hc : p.IsHomogeneous 0 := (mem_harmonicSubmodule_iff.mp hp).1
  rw [← totalDegree_zero_iff_isHomogeneous,totalDegree_eq_zero_iff_eq_C] at hc
  refine ⟨p.coeff 0,fun u => ?_⟩
  rw [sphereEval_apply]
  conv_lhs => rw [hc]
  exact eval_C _

theorem linear {Y : Field} (hY : Y ∈ Harm 1) :
    ∃ a : Ambient 2, ∀ u, Y u = ⟪a,u.val⟫ := by
  obtain ⟨p,hp,rfl⟩ := mem_sphericalHarmonicSubmodule_iff.mp hY
  have he : p = ∑ i : Fin 3, p.coeff (Finsupp.single i 1) • X i := by
    rw [← homogeneousComponent_one_eq_sum p,
      homogeneousComponent_eq_self (mem_harmonicSubmodule_iff.mp hp).1]
  refine ⟨(EuclideanSpace.equiv (Fin 3) ℝ).symm fun i => p.coeff (Finsupp.single i 1),fun u => ?_⟩
  rw [sphereEval_apply,he]
  simp [PiLp.inner_apply,mul_comm]

def value (d : ℕ) := 2 - (d:ℝ)*(d+1)

theorem high {d : ℕ} (h : 2 ≤ d) : value d ≤ -4 := by
  unfold value
  have : (2:ℝ) ≤ d := by exact_mod_cast h
  nlinarith

structure Orthogonal (w q : Field) : Prop where
  mean : ∫ u, w u ∂area 2 = 0
  trans : ∀ a : Ambient 2, ∫ u : S, q u * ⟪a,u.val⟫ ∂area 2 = 0

def Moments (w r : Field) : Prop :=
  ∀ d : ℕ, ∀ Y ∈ Harm d,
    ∫ u, r u * Y u ∂area 2 = value d * ∫ u, w u * Y u ∂area 2

variable {w q r : Field}

theorem per_degree (hw : Orthogonal w q) (hr : Moments w r) (d : ℕ) {Y : Field}
    (hY : Y ∈ Harm d) :
    ⟪embedL r,embedL Y⟫ * ⟪embedL Y,embedL w⟫ ≤
      (-4 : ℝ) * (⟪embedL q,embedL Y⟫ * ⟪embedL Y,embedL w⟫) +
      ⟪embedL q,embedL Y⟫ * ⟪embedL Y,embedL q⟫ := by
  rw [real_inner_comm (embedL w) (embedL Y),real_inner_comm (embedL q) (embedL Y),
    pairing,pairing,pairing,hr d Y hY]
  by_cases h : d = 0
  · subst d
    obtain ⟨c,hc⟩ := constant hY
    simp_rw [hc,integral_mul_const,hw.mean,zero_mul,mul_zero,zero_add]
    exact mul_self_nonneg _
  by_cases h' : d = 1
  · subst d
    obtain ⟨a,ha⟩ := linear hY
    simp_rw [ha,hw.trans]
    norm_num [value]
  have hv := high (show 2 ≤ d by omega)
  have he := mul_le_mul_of_nonneg_right hv (sq_nonneg (∫ u, w u * Y u ∂area 2))
  linarith [sq_nonneg (2*(∫ u, w u * Y u ∂area 2) - ∫ u, q u * Y u ∂area 2)]

/-- On the stable space, write q=w/H and r=(Δ+2)w. The degree-one
coefficient of q vanishes, while the mean of w vanishes. -/
theorem estimate (hw : Orthogonal w q) (hr : Moments w r) :
    ∫ u, r u * w u ∂area 2 ≤
      -4 * (∫ u, q u * w u ∂area 2) + ∫ u, q u * q u ∂area 2 := by
  let B := sphericalHarmonicToSphereHilbertBasis (σ := Fin 3)
  rw [← pairing,← pairing,← pairing]
  refine hasSum_le ?_ (B.hasSum_inner_mul_inner (embedL r) (embedL w))
    (((B.hasSum_inner_mul_inner (embedL q) (embedL w)).mul_left (-4)).add
      (B.hasSum_inner_mul_inner (embedL q) (embedL q)))
  intro i
  obtain ⟨Y,hY,he⟩ := mem_sphericalHarmonicToSphereLpSubmodule_iff.mp
    (sphericalHarmonicToSphereHilbertBasis_mem i)
  change embedL Y = B i at he
  simp only [← he]
  exact per_degree hw hr i.1 hY

theorem decay (hw : Orthogonal w q) (hr : Moments w r)
    (hb : ∀ u, q u * q u ≤ 2 * (q u * w u)) :
    ∫ u, r u * w u ∂area 2 ≤ -2 * (∫ u, q u * w u ∂area 2) := by
  have hh : ∫ u, q u * q u ∂area 2 ≤ ∫ u, 2 * (q u * w u) ∂area 2 :=
    integral_mono ((q.continuous.mul q.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
      ((continuous_const.mul (q.continuous.mul w.continuous)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) hb
  rw [integral_const_mul] at hh
  linarith [estimate hw hr]

end Spectrum
end Orlicz.Counter.Time
