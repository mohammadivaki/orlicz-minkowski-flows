import Orlicz.ChristoffelDualGeometry

/-! # Bounds for the polar support and principal radii

At corresponding points the product of the supports equals the inner
product of the two normals. Projection onto the second tangent plane
shortens a unit vector in the first tangent plane by a factor at least
this inner product.
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open ParabolicCurvature ParabolicCurvature.Analysis ParabolicCurvature.Evolution

namespace Orlicz.Christoffel

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000

variable {n k : ℕ} {a b p t T : ℝ} {F : (Fin n → ℝ) → ℝ}
    {f : Ambient n → ℝ} {P : Point n → ℝ} {u : ℝ → Ambient n → ℝ}

open Short (projection Endomorphism)
open Polar
namespace PolarFlow
variable {z : Point n}
set_option maxHeartbeats 1500000

open DualSupport (Strict ray)
open Continuation (directionOf)
variable {s : Ambient n → ℝ} {y : Directions n}
variable {d D : ℝ} {r : Fin n → ℝ} {v : Ambient n}

theorem projection_bounds (x y : Directions n) (hu : ‖v‖ = 1) (hv : ⟪y.val,v⟫ = 0) :
    ⟪x.val,y.val⟫^2 ≤ ‖projection x.val v‖^2 ∧ ‖projection x.val v‖ ≤ 1 := by
  have hc := abs_real_inner_le_norm (projection y.val x.val) v
  have hpv : projection y.val v = v := by
    rw [Short.projection_apply,Newton.project,hv,zero_smul,sub_zero]
  rw [← projection_inner,hpv] at hc
  rw [hu,mul_one] at hc
  have he := pow_le_pow_left₀ (abs_nonneg _) hc 2
  rw [sq_abs,projection_norm,unit_norm,real_inner_comm x.val y.val] at he
  have hp := projection_norm x v
  rw [hu] at hp
  constructor
  · linarith
  · nlinarith [sq_nonneg ⟪x.val,v⟫]

theorem quadratic_bound (hr : Radii (data s y.val) r)
    (hd : 0 < d) (hD : 0 < D) (hb : ∀ i, r i ∈ Icc d D)
    {w : Directions n} (hu : ‖v‖ = 1) (hv : ⟪w.val,v⟫ = 0) :
    let l := projection y.val v
    ⟪l,(Short.state s y.val).2.2 l⟫ ∈ Icc (d * ⟪y.val,w.val⟫^2) (n * D) := by
  let l := projection y.val v
  let Q := (data s y.val).1.2.2
  have hp := projection_bounds y w hu hv
  refine ⟨(mul_le_mul_of_nonneg_left hp.1 hd.le).trans (radii_lower hr (fun i => (hb i).1) v),?_⟩
  have hq : ‖Q‖ ≤ n * D := shape_bound hr hD (fun i => (hb i).2)
  have hl : ‖l‖ ≤ 1 := hp.2
  calc
    ⟪l,Q l⟫ ≤ ‖l‖ * ‖Q l‖ := real_inner_le_norm _ _
    _ ≤ 1 * (‖Q‖ * 1) := mul_le_mul hl
      ((Q.le_opNorm l).trans (mul_le_mul_of_nonneg_left hl (norm_nonneg _)))
      (norm_nonneg _) zero_le_one
    _ ≤ _ := by simpa using hq

theorem radius_identity (hs : Strict s) (hu : ‖v‖ = 1) (hv : ⟪y.val,v⟫ = 0)
    {R : ℝ} (he : (Short.state s y.val).2.2 v = R • v) :
    let x := ray s y
    let l := projection x.val v
    R * (⟪x.val,y.val⟫ * ⟪l,(Short.state (DualSupport.dual s) x.val).2.2 l⟫) = 1 := by
  let x := ray s y
  let G := (Short.state (DualSupport.dual s) x.val).2.2
  let l := projection x.val v
  have hc := hs.composition y hv
  rw [he,map_smul,map_smul,map_smul] at hc
  have ht := congrArg (fun w => ⟪v,w⟫) hc
  simp only [real_inner_smul_right,DualSupport.projection_pair y hv,
    real_inner_self_eq_norm_sq,hu,one_pow] at ht
  have hp : ⟪l,G l⟫ = ⟪v,G l⟫ := by
    rw [show l = projection x.val v by rfl,← projection_inner,Short.projection_apply x.val
      (G (projection x.val v)),Newton.project,DualSupport.tangent_state,zero_smul,sub_zero]
  change R * (⟪x.val,y.val⟫ * ⟪l,G l⟫) = 1
  rw [hp,hs.incidence]
  change s y.val * DualSupport.dual s x.val * (R * ⟪v,G l⟫) = 1 at ht
  linear_combination ht

theorem scalar_radius {c θ R Q U : ℝ} (hc : 0 < c) (hd : 0 < d)
    (hθ : θ ∈ Icc c 1) (hQ : Q ∈ Icc (d*θ^2) U) (_hR : 0 < R)
    (he : R * (θ * Q) = 1) : R ∈ Icc U⁻¹ (c * (d*c^2))⁻¹ := by
  have hθ' := hc.trans_le hθ.1
  have hQ' := (mul_pos hd (sq_pos_of_pos hθ')).trans_le hQ.1
  have hp : θ * Q ≤ U := by simpa using mul_le_mul hθ.2 hQ.2 hQ'.le zero_le_one
  have hq : c * (d*c^2) ≤ θ * Q := mul_le_mul hθ.1
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc.le hθ.1 2) hd.le).trans hQ.1)
    (by positivity) hθ'.le
  have hi : R = (θ * Q)⁻¹ := by
    rw [← one_div,eq_div_iff (mul_pos hθ' hQ').ne',he]
  rw [hi]
  exact ⟨inv_anti₀ (mul_pos hθ' hQ') hp,inv_anti₀ (by positivity) hq⟩

theorem compact (hs : Strict s) (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (hD : 0 < D)
    (hh : DualSupport.dual s (ray s y).val ∈ Icc a b)
    (hp : ‖position (data (DualSupport.dual s) (ray s y).val)‖ ∈ Icc a b)
    (hr : Radii (data (DualSupport.dual s) (ray s y).val) r)
    (hR : ∀ i, r i ∈ Icc d D) :
    data s y.val ∈ compactRegion n b⁻¹ a⁻¹ ((n:ℝ)*D)⁻¹
      ((a/b)*(d*(a/b)^2))⁻¹ := by
  rw [point,hs.position,norm_smul,unit_norm,mul_one,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (hs.pos y))] at hp
  have hsy : s y.val ∈ Icc b⁻¹ a⁻¹ := by
    simpa using (show (s y.val)⁻¹⁻¹ ∈ Icc b⁻¹ a⁻¹ from
      ⟨inv_anti₀ (ha.trans_le hp.1) hp.2,inv_anti₀ ha hp.1⟩)
  have hx : ‖position (data s y.val)‖ ∈ Icc b⁻¹ a⁻¹ := by
    rw [point,← inv_inv ‖LabelFlow.inverseGauss s y.val‖,← hs.value]
    exact ⟨inv_anti₀ (ha.trans_le hh.1) hh.2,inv_anti₀ ha hh.1⟩
  have hc : ⟪(ray s y).val,y.val⟫ ∈ Icc (a/b) 1 := by
    refine ⟨?_,by simpa using real_inner_le_norm (ray s y).val y.val⟩
    rw [hs.incidence,div_eq_mul_inv]
    exact mul_le_mul hh.1 hsy.1 (inv_pos.mpr hb).le (hs.dual_pos _).le
  obtain ⟨B,hB,hb'⟩ := hs.model
  have hG : Radii (data s y.val) (B.radii y) := hB ▸ data_radii B hb' y
  obtain ⟨e,he,hv⟩ := axes hG
  apply compactRegion_mem (inv_pos.mpr hb) (by positivity) hsy hx hG
  intro i
  have hu : ‖e i‖ = 1 := by
    have hh := he.orth i i
    rw [real_inner_self_eq_norm_sq,ite_eq_left rfl] at hh
    nlinarith [norm_nonneg (e i)]
  exact scalar_radius (div_pos ha hb) hd hc
    (quadratic_bound hr hd hD hR hu (he.normal i)) (hG.1 i)
    (radius_identity hs hu (he.normal i) (hv i))

end PolarFlow

end Orlicz.Christoffel
