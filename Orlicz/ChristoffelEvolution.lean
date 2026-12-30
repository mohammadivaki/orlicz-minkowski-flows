import Orlicz.ChristoffelSpeed

/-! # The evolution of the quotient, (5.3)

Write q = (∂ₜh)/h. At a fixed point x we keep q(x) constant in the
spatial differentiation of h(q-q(x)). The Hessian of this product at x
is h ∇²q + dh ⊗ dq + dq ⊗ dh. Thus the product includes the drift in (5.3).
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

def scaleJet (z : Point n) (c : ℝ) : Point n :=
  ((z.1.1,c * z.1.2.1,c • z.1.2.2),c • z.2)

theorem scale_radii {z : Point n} {r : Fin n → ℝ} (hr : Radii z r) (ha : 0 < a) :
    Radii (scaleJet z a) (a • r) := by
  obtain ⟨hp,e,he,hd⟩ := hr
  refine ⟨gammaPlus_smul hp ha,e,he,?_⟩
  funext i j
  change ⟪e i,a • z.1.2.2 (e j)⟫ = _
  rw [real_inner_smul_right,show ⟪e i,z.1.2.2 (e j)⟫ = Newton.diag r i j from
    congrFun (congrFun hd i) j]
  simp [Newton.diag,mul_ite]

theorem Speed.scale (E : Speed k p f F P) (H : Assumption51 F)
    {z : Point n} {r : Fin n → ℝ} (hz : z ∈ rootDomain n)
    (hu : ‖z.1.1‖ = 1) (hr : Radii z r) (ha : 0 < a) :
    P (scaleJet z a) = a ^ (2 - p + k) * (P z + z.1.2.1) - a * z.1.2.1 := by
  have hm : scaleJet z a ∈ rootDomain n := by
    refine ⟨hz.1,mul_pos ha hz.2.1,fun v hv => ?_⟩
    change 0 < ⟪v.val,a • z.1.2.2 v.val⟫
    rw [real_inner_smul_right]
    exact mul_pos ha (hz.2.2 v hv)
  rw [E.value _ hm _ (scale_radii hr ha) hu,E.value _ hz _ hr hu,
    H.homogeneous r hr.1 a ha]
  simp only [scaleJet,Real.mul_rpow ha.le hz.2.1.le,Real.rpow_add ha,Real.rpow_natCast,mul_pow]
  ring

theorem Speed.euler (E : Speed k p f F P) (H : Assumption51 F)
    {s : Ambient n → ℝ} {x : Directions n} {r : Fin n → ℝ}
    (hz : data s x.val ∈ rootDomain n) (hr : Radii (data s x.val) r) :
    Analysis.rate P s x.val (delta s x.val) =
      (2-p+k) * (P (data s x.val) + s x.val) - s x.val := by
  let z := data s x.val
  have he : scaleJet z 1 = z := by simp [scaleJet]
  have hs : HasDerivAt (scaleJet z) (delta s x.val) 1 := by
    have d := hasDerivAt_id' (1:ℝ)
    have h := ((hasDerivAt_const (1:ℝ) z.1.1).prodMk
      ((d.mul_const z.1.2.1).prodMk (d.smul_const z.1.2.2))).prodMk (d.smul_const z.2)
    rw [one_mul,one_smul,one_smul] at h
    exact h
  have hd := ((E.smooth.contDiffAt ((rootDomain_open n).mem_nhds hz)).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq _ hs he.symm
  have dd := (((hasDerivAt_id' (1:ℝ)).rpow_const (p:=2-p+k) (Or.inl one_ne_zero)).mul_const
    (P z + z.1.2.1)).sub ((hasDerivAt_id' (1:ℝ)).mul_const z.1.2.1)
  have heq : P ∘ scaleJet z =ᶠ[𝓝 1] fun a => a ^ (2-p+k)*(P z + z.1.2.1) - a*z.1.2.1 := by
    filter_upwards [eventually_gt_nhds (zero_lt_one' ℝ)] with a ha
    exact E.scale H hz (unit_norm x) hr ha
  have hh := hd.unique (dd.congr_of_eventuallyEq heq)
  simp only [one_mul,Real.one_rpow,mul_one] at hh
  exact hh

def quotient (P : Point n → ℝ) (u : ℝ → Ambient n → ℝ) (t : ℝ) (v : Ambient n) :=
  radialSpeed P u t v / u t v

theorem quotient_val (P : Point n → ℝ) (u : ℝ → Ambient n → ℝ) (t : ℝ) (x : Directions n) :
    quotient P u t x.val = P (data (u t) x.val) / u t x.val := by
  simp [quotient,radialSpeed,Continuation.unit]

theorem slice_radii (S : Analysis.Flow P (rootDomain n) (Icc 0 T) u) (ht : t ∈ Icc 0 T)
    (x : Directions n) : ∃ r, Radii (data (u t) x.val) r := by
  obtain ⟨M,he,hm⟩ := support_model (S.smooth ht) (fun y => (S.eqn _ ht y).1.2)
  rw [← he]
  exact ⟨_,data_radii M hm x⟩

theorem eq_5_3 (E : Speed k p f F P) (H : Assumption51 F)
    (S : Analysis.Flow P (rootDomain n) (Icc 0 T) u) (ht : t ∈ Ioo 0 T) (x : Directions n) :
    let q := quotient P u t x.val
    HasDerivAt (fun r => quotient P u r x.val)
      (Analysis.rate P (u t) x.val
        (delta (fun v => radialSpeed P u t v - q * u t v) x.val) / u t x.val +
        (1 + k - p) * (q+1) * q) t := by
  have ht' := Ioo_subset_Icc_self ht
  have h := S.eqn _ ht' x
  have hp : 0 < u t x.val := h.1.2.1
  obtain ⟨r,hr⟩ := slice_radii S ht' x
  have hu := (S.smooth ht' x).of_le (show (2:WithTop ℕ∞) ≤ ∞ by simp)
  have hv := mixed_speed S.base (rootDomain_open n) E.smooth (fun q hq y => (S.eqn _ hq y).1)
  have hs : ContDiffAt ℝ 2 (radialSpeed P u t) x.val :=
    ((hv.slices _ ht').contDiffAt ((LabelFlow.offZero_open n).mem_nhds
      (LabelFlow.offZero_dir x))).of_le (by simp)
  have hd := (S.speed_eqn (rootDomain_open n) E.smooth ht x).div
    (h.2.hasDerivAt (Icc_mem_nhds ht.1 ht.2)) hp.ne'
  dsimp only
  convert hd using 1
  · rfl
  rw [delta_sub hs (contDiffAt_const.mul hu),delta_smul hu,map_sub,map_smul,smul_eq_mul,
    E.euler H h.1 hr,quotient_val]
  have he : radialSpeed P u t x.val = P (data (u t) x.val) := by
    simp [radialSpeed,Continuation.unit]
  rw [he]
  field_simp
  ring

end Orlicz.Christoffel
