import Orlicz.CounterModes
import Orlicz.CounterTimeSymmetry

/-! # The energy inequality at the reference translate -/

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

attribute [local instance] derivativesGroup derivativesSpace bilinearGroup bilinearSpace
  dualGroup dualSpace derivativesFinite

open ParabolicCurvature ParabolicCurvature.Evolution

namespace Spectrum
variable {G : Point 2 → ℝ} {w : Ambient 2 → ℝ}

theorem ref_weight (u : Directions 2) : weight 0 0 u = 1 / Hp 0 0 0 u := by
  rw [weight,g_zero]
  rfl

theorem weight_bounds (u : Directions 2) : weight 0 0 u ∈ Icc (1/2:ℝ) 2 := by
  rw [ref_weight]
  have h := entry u
  have hp : 0 < Hp 0 0 0 u := lt_of_lt_of_le (by norm_num) h.1
  constructor
  · rw [le_div_iff₀ hp]; linarith [h.2]
  · rw [div_le_iff₀ hp]; linarith [h.1]

def refWeight : Field :=
  ⟨weight 0 0,weight_cont small_zero x_zero 0⟩

theorem moments (A : Scalar.Operator (f 0) (fun _ => 1) G)
    (hw : ∀ u : Directions 2, ContDiffAt ℝ 2 w u.val)
    {v r : Field} (hv : ∀ u, v u = w u.val) (hr : ∀ u, r u = weight 0 0 u * L G (base 0 0) w u) :
    Moments v r := by
  intro d Y hY
  obtain ⟨p,hp,rfl⟩ := mem_sphericalHarmonicSubmodule_iff.mp hY
  have he := symmetry small_zero x_zero A 0
    (v := homogPolyExt d p) (fun u => (homog_smooth _ _ u).of_le (by simp)) hw
  change (∫ u, weight 0 0 u * homogPolyExt d p u.val * L G (base 0 0) w u ∂area 2) =
    ∫ u, weight 0 0 u * w u.val * L G (base 0 0) (homogPolyExt d p) u ∂area 2 at he
  refine Eq.trans ?_ (he.trans ?_)
  · apply integral_congr_ae
    filter_upwards with u
    rw [hr,homogPolyExt_sphere]
    ring
  · rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with u
    rw [hv,ref_weight]
    linear_combination w u.val * weighted_mode A hp u

theorem energy (A : Scalar.Operator (f 0) (fun _ => 1) G)
    (hw : ∀ u : Directions 2, ContDiffAt ℝ 2 w u.val)
    (hm : ∫ u : Directions 2, w u.val ∂area 2 = 0)
    (ht : ∀ a : Ambient 2, ∫ u, weight 0 0 u * w u.val * ⟪a,u.val⟫ ∂area 2 = 0) :
    ∫ u, weight 0 0 u * L G (base 0 0) w u * w u.val ∂area 2 ≤
      -2 * ∫ u, weight 0 0 u * w u.val * w u.val ∂area 2 := by
  let v : Field := ⟨fun u => w u.val, (δ_cont hw).fst.snd.fst⟩
  let r : Field := ⟨fun u => weight 0 0 u * L G (base 0 0) w u,
    refWeight.continuous.mul ((rate_cont (rate_smooth small_zero x_zero A 0)).clm_apply
      (δ_cont hw))⟩
  have hh : Orthogonal v (refWeight*v) := ⟨hm,ht⟩
  have hr : Moments v r := moments A hw (fun _ => rfl) (fun _ => rfl)
  apply decay hh hr
  intro u
  change weight 0 0 u * w u.val * (weight 0 0 u * w u.val) ≤
    2 * (weight 0 0 u * w u.val * w u.val)
  have he := weight_bounds u
  have hp : 0 ≤ weight 0 0 u := le_trans (by norm_num) he.1
  linarith [mul_le_mul_of_nonneg_right he.2 (mul_nonneg hp (sq_nonneg (w u.val)))]

end Spectrum
end Orlicz.Counter.Time
