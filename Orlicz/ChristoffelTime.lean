import Orlicz.ChristoffelContact
import Orlicz.ChristoffelBounds

/-! # The time derivative of the inverse form at a principal axis

The commutation of time and space derivatives follows the proof of
ParabolicCurvature.Analysis.Flow.speed_eqn.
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

open Spherical.Newton Homotopy GuanMa GuanMa.Parallel Pinching
namespace InverseForm
variable (x : Directions n) (B : WeakLimit.Support (Ambient n) n)
    (i : Fin n) {m ε : ℝ}
open LabelFlow

theorem component_time (E : Speed k p f F P)
    (H : Analysis.Flow P (rootDomain n) (Icc 0 T) u) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun r => Newton.component B (u r) x i)
      (Newton.component B (radialSpeed P u t) x i) t := by
  let V := radialSpeed P u
  have hv : Mixed 0 T (offZero n) V :=
    mixed_speed H.base (rootDomain_open n) E.smooth (fun t ht x => (H.eqn t ht x).1)
  have he := H.derivative_radial
  have he' (r) (hr : r ∈ Icc 0 T) (y) (hy : y ∈ offZero n) :
      HasDerivWithinAt (fun t => fderiv ℝ (u t) y) (fderiv ℝ (V r) y) (Icc 0 T) r := by
    have hh := H.base.derivative.continuous_time hy
    have hc := hv.derivative.continuous_time hy
    have hd (q) (hq : q ∈ Ioo 0 T) :=
      derivative_of_spatial H.base hv he hq hy
    rcases hr.1.eq_or_lt with h0|hl
    · subst r
      have hlim : Tendsto (fun s => deriv (fun t => fderiv ℝ (u t) y) s) (𝓝[>] 0)
          (𝓝 (fderiv ℝ (V 0) y)) := by
        apply ((hc 0 hr).tendsto.mono_left
          (nhdsWithin_le_of_mem (Icc_mem_nhdsGT (ht.1.trans ht.2)))).congr'
        filter_upwards [Ioo_mem_nhdsGT (ht.1.trans ht.2)] with s hs
        exact (hd s hs).deriv.symm
      exact (hasDerivWithinAt_Ici_of_tendsto_deriv
        (fun q hq => (hd q hq).differentiableAt.differentiableWithinAt)
        ((hh 0 hr).mono Ioo_subset_Icc_self) (Ioo_mem_nhdsGT (ht.1.trans ht.2)) hlim).mono
          Icc_subset_Ici_self
    rcases hr.2.eq_or_lt with hT|hl'
    · subst r
      have hlim : Tendsto (fun s => deriv (fun t => fderiv ℝ (u t) y) s) (𝓝[<] T)
          (𝓝 (fderiv ℝ (V T) y)) := by
        apply ((hc T hr).tendsto.mono_left
          (nhdsWithin_le_of_mem (Icc_mem_nhdsLT (ht.1.trans ht.2)))).congr'
        filter_upwards [Ioo_mem_nhdsLT (ht.1.trans ht.2)] with s hs
        exact (hd s hs).deriv.symm
      exact (hasDerivWithinAt_Iic_of_tendsto_deriv
        (fun q hq => (hd q hq).differentiableAt.differentiableWithinAt)
        ((hh T hr).mono Ioo_subset_Icc_self) (Ioo_mem_nhdsLT (ht.1.trans ht.2)) hlim).mono
          Icc_subset_Iic_self
    exact (hd r ⟨hl,hl'⟩).hasDerivWithinAt
  have h₀ := (he t (Ioo_subset_Icc_self ht) x.val (offZero_dir x)).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)
  have h₁ := derivative_of_spatial H.base hv he ht (offZero_dir x)
  have h₂ := derivative_of_spatial H.base.derivative hv.derivative he' ht (offZero_dir x)

  let v := (basis B x i).val
  have hd := h₁.clm_apply (hasDerivAt_const t x.val)
  have he'' := (h₂.clm_apply (hasDerivAt_const t v)).clm_apply (hasDerivAt_const t v)
  simp only [map_zero,add_zero] at hd he''
  simp only [Newton.component,hess_apply,OrthonormalBasis.inner_eq_ite,ite_true,mul_one]
  exact (he''.sub hd).add h₀

def tangentPairs (n : ℕ) :=
  {v : Directions n × Directions n | ⟪v.1.val,v.2.val⟫ = 0}

theorem pairs_compact (n : ℕ) : IsCompact (tangentPairs n) :=
  (isClosed_eq (show Continuous (fun v : Directions n × Directions n => ⟪v.1.val,v.2.val⟫)
    by fun_prop) continuous_const).isCompact

def test (u : ℝ → Ambient n → ℝ) (t : ℝ) (x v : Directions n) :=
  (u t x.val * ⟪v.val,(data (u t) x.val).1.2.2 v.val⟫)⁻¹

theorem test_pos (S : Analysis.Flow P (rootDomain n) (Icc 0 T) u)
    (ht : t ∈ Icc 0 T) {v : Directions n} (hv : (x,v) ∈ tangentPairs n) :
    0 < test u t x v :=
  inv_pos.mpr (mul_pos (S.eqn _ ht x).1.2.1 ((S.eqn _ ht x).1.2.2 _ hv))

theorem test_axis (u : ℝ → Ambient n → ℝ) (t : ℝ) :
    test u t x (axis B x i) = (u t x.val * Newton.component B (u t) x i)⁻¹ := by
  unfold test Analysis.data
  simp only [Newton.component,hess_apply,OrthonormalBasis.inner_eq_ite,ite_true,mul_one]
  change (u t x.val * ⟪direction B x i,(Short.state (u t) x.val).2.2 (direction B x i)⟫)⁻¹ = _
  rw [Short.state_form _ _ _ _ (perpendicular B x i) (perpendicular B x i),form,dot,
    ite_eq_left rfl,mul_one]
  unfold direction
  ring

theorem actual_axis (h : B.s = u t) :
    test u t x (axis B x i) = (B.s x.val * B.radii x i)⁻¹ := by
  rw [test_axis,← h,at_axis]

theorem least_axis (h : B.s = u t) (hs : B.Strict) (hn : 0 < n)
    {v : Directions n} (hv : (x,v) ∈ tangentPairs n) :
    test u t x v ≤ test u t x (axis B x ⟨0,hn⟩) := by
  rw [actual_axis x B _ h]
  unfold test
  rw [← h]
  apply (inv_le_inv₀ _ (mul_pos (B.positive x) (hs _ _))).mpr
  · apply mul_le_mul_of_nonneg_left _ (B.positive _).le
    let V := tangentVector x v hv
    have hu : ‖V‖ = 1 := norm_eq_of_mem_sphere v
    change _ ≤ ⟪v.val,(Short.state B.s x.val).2.2 v.val⟫
    rw [Short.state_form _ _ _ _ hv hv]
    change _ ≤ form B.s x.val V.val V.val
    rw [quadratic]
    calc
      _ = ∑ j, B.radii x ⟨0,hn⟩ * ⟪basis B x j,V⟫ ^ 2 := by
        rw [← Finset.mul_sum,(basis B x).sum_sq_inner_right,hu,one_pow,mul_one]
      _ ≤ _ := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
        (B.ordered x (show (⟨0,hn⟩:Fin n) ≤ j from Nat.zero_le _)) (sq_nonneg _)
  · apply mul_pos (B.positive x)
    change 0 < ⟪v.val,(Short.state B.s x.val).2.2 v.val⟫
    rw [Short.state_form _ _ _ _ hv hv]
    let V := tangentVector x v hv
    change 0 < form B.s x.val V.val V.val
    rw [quadratic]
    have hn' : 0 < ∑ j, ⟪basis B x j,V⟫ ^ 2 := by
      rw [(basis B x).sum_sq_inner_right,show ‖V‖ = 1 from norm_eq_of_mem_sphere v,one_pow]
      exact one_pos
    have hex : ∃ j, 0 < ⟪basis B x j,V⟫ ^ 2 := by
      by_contra! h'
      exact hn'.not_ge (Finset.sum_nonpos fun j _ => h' j)
    obtain ⟨j,hj'⟩ := hex
    exact Finset.sum_pos' (fun a _ => mul_nonneg (hs x a).le (sq_nonneg _))
      ⟨j,Finset.mem_univ _,mul_pos (hs x j) hj'⟩

def radiusProduct (q : Point n × Ambient n) :=
  q.1.1.2.1 * ⟪q.2,q.1.1.2.2 q.2⟫

theorem product_continuous : Continuous (radiusProduct (n:=n)) := by
  unfold radiusProduct
  fun_prop

theorem test_continuous (S : Analysis.Flow P (rootDomain n) (Icc 0 T) u)
    {R : ℝ} (hR : R ∈ Icc 0 T) :
    ContinuousOn (fun q : Icc (0:ℝ) R × (Directions n × Directions n) =>
      test u q.1 q.2.1 q.2.2) (univ ×ˢ tangentPairs n) := by
  let j : Icc (0:ℝ) R → Icc (0:ℝ) T := Set.inclusion (Icc_subset_Icc_right hR.2)
  have hc : Continuous j := continuous_inclusion _
  let Y := Icc (0:ℝ) R × (Directions n × Directions n)
  let A (q : Y) := Analysis.data (u q.1) q.2.1.val
  let W (q : Y) := q.2.2.val
  have hd : Continuous A := S.dataContinuous.comp
    ((hc.comp continuous_fst).prodMk continuous_snd.fst)
  have hw : Continuous W := continuous_subtypeVal.comp continuous_snd.snd
  have hh : Continuous (fun q : Y => radiusProduct (A q,W q)) :=
    product_continuous.comp (hd.prodMk hw)
  refine hh.continuousOn.inv₀ ?_
  intro q hq
  have hp := test_pos q.2.1 S (j q.1).prop (v:=q.2.2) hq.2
  exact (inv_pos.mp hp).ne'

private theorem maximum_aux {X : Type} [TopologicalSpace X] {K : Set (X × X)} {R : ℝ}
    (hK : IsCompact K) (hR : 0 ≤ R) {y v : X} (hv : (y,v) ∈ K) {U : ℝ → X → X → ℝ}
    (hf : ContinuousOn (fun q : Icc (0:ℝ) R × (X × X) => U q.1 q.2.1 q.2.2)
      (univ ×ˢ K)) :
    ∃ t ∈ Icc 0 R, ∃ x v : X, (x,v) ∈ K ∧
      ∀ s ∈ Icc 0 R, ∀ y w : X, (y,w) ∈ K → U s y w ≤ U t x v := by
  let L := (univ : Set (Icc (0:ℝ) R)) ×ˢ K
  have hc : IsCompact L := isCompact_univ.prod hK
  have he : L.Nonempty := ⟨(⟨0,le_rfl,hR⟩,y,v),trivial,hv⟩
  obtain ⟨q,hq,hm⟩ := hc.exists_isMaxOn he hf
  refine ⟨q.1.val,q.1.prop,q.2.1,q.2.2,hq.2,?_⟩
  intro s hs z w hzw
  have h : (⟨s,hs⟩,z,w) ∈ L := ⟨trivial,hzw⟩
  exact hm h

theorem maximum (S : Analysis.Flow P (rootDomain n) (Icc 0 T) u)
    {R : ℝ} (hR : R ∈ Icc 0 T) {y v : Directions n} (hv : (y,v) ∈ tangentPairs n) :
    ∃ t ∈ Icc 0 R, ∃ x v : Directions n, (x,v) ∈ tangentPairs n ∧
      ∀ s ∈ Icc 0 R, ∀ y w : Directions n, (y,w) ∈ tangentPairs n →
        test u s y w ≤ test u t x v :=
  maximum_aux (U:=test u) (pairs_compact n) hR.1 hv (test_continuous S hR)

end InverseForm
end Orlicz.Christoffel
