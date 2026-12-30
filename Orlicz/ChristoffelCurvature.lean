import Orlicz.ChristoffelTime

/-! # The maximum principle for the inverse radii and the two curvature bounds -/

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

theorem scalar_contact {W h r R q : ℝ} (hh : 0 < h) (hr : 0 < r)
    (hw : h ≤ W) (hq : 0 < q)
    (hc : q*ε - (q-1)*(r/h) ≤ R/W)
    (hd : (W-h)*r + h*(R-r) ≤ 0) : h^2*ε ≤ h*r := by
  have hw' := hh.trans_le hw
  have he := (le_div_iff₀ hw').mp hc
  have he' : (q*ε*h-(q-1)*r)*W ≤ R*h := by
    have H := mul_le_mul_of_nonneg_right he hh.le
    rw [show (q*ε*h-(q-1)*r)*W = (q*ε - (q-1)*(r/h))*W*h by field_simp]
    exact H
  have hk : ε*h ≤ r := by
    apply le_of_mul_le_mul_right _ (mul_pos hq hw')
    linarith only [he',hd,mul_le_mul_of_nonneg_right hw hr.le]
  linarith only [mul_le_mul_of_nonneg_left hk hh.le]

theorem contact_lower (E : Speed k p f F P) (H : Assumption51 F)
    (hf : PositiveSmooth f) (hp : 2 ≤ p) (hk : 0 < k)
    (S : Analysis.Flow P (rootDomain n) (Icc 0 T) u) (ht : t ∈ Ioo 0 T)
    (hs : B.Strict) (hb : B.s = u t)
    (hm : ∀ s ∈ Icc 0 t, ∀ y w : Directions n, (y,w) ∈ tangentPairs n →
      test u s y w ≤ test u t x (axis B x i))
    (hc : ε ≤ normalTest f (p+k-1) 1 (x,axis B x i))
    (hv : 0 ≤ P (data (u t) x.val)) :
    B.s x.val ^ 2 * ε ≤ B.s x.val * B.radii x i := by
  let V := radialSpeed P u t
  have ht' := Ioo_subset_Icc_self ht
  have hV : Newton.Smooth V := by
    have h := mixed_speed S.base (rootDomain_open n) E.smooth (fun r hr y => (S.eqn _ hr y).1)
    exact fun y => (h.slices _ ht').contDiffAt ((LabelFlow.offZero_open n).mem_nhds
      (LabelFlow.offZero_dir y))
  have he (y : Directions n) : V y.val = P (data (u t) y.val) := by
    simp [V,radialSpeed,Continuation.unit]
  have hw (y : Directions n) : V y.val + B.s y.val =
      f y.val * B.s y.val ^ (2-p) * F (B.radii y) ^ k := by
    have hz := (S.eqn _ ht' y).1
    rw [he,← hb]
    rw [← hb] at hz
    rw [E.value _ hz _ (data_radii B hs y) (unit_norm y)]
    exact sub_add_cancel _ _
  have hx (y j) : (B.s y.val * B.radii y j)⁻¹ ≤ test u t x (axis B x i) := by
    rw [← actual_axis y B j hb]
    exact hm t ⟨ht.1.le,le_rfl⟩ y _ (perpendicular B y j)
  have hs' := at_maximum x B i H hf hp hk hs hx (actual_axis x B i hb) hc hV hw
  have h₀ := (S.eqn t ht' x).2.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  rw [← he] at h₀
  have hd := h₀.mul (component_time x B i E S ht)
  have hh := B.positive x
  have hr := hs x i
  have hne : u t x.val * Newton.component B (u t) x i ≠ 0 := by
    rw [← hb,at_axis]
    exact (mul_pos hh hr).ne'
  have htime := LabelFlow.left_time_derivative (T:=t) ⟨ht.1,le_rfl⟩
    (hd.inv hne).hasDerivWithinAt (fun s h => by
      simpa only [test_axis,Pi.inv_apply,Pi.mul_apply] using hm s h x (axis B x i) (perpendicular B x i))
  have ht0 := neg_nonneg.mp ((le_div_iff₀ (sq_pos_of_ne_zero hne)).mp htime |>.trans'
    (zero_mul _).symm.le)
  simp only [← hb,at_axis] at ht0
  apply scalar_contact hh hr (show B.s x.val ≤ V x.val + B.s x.val by
    rw [he]; exact le_add_of_nonneg_left hv) (show 0 < p+(k:ℝ)-1 by
      linarith [Nat.cast_nonneg (α:=ℝ) k]) hs'
  simp only [V,add_sub_cancel_right]
  exact ht0

theorem inverse_bound (hn : 0 < n) (E : Speed k p f F P) (H : Assumption51 F)
    (hf : PositiveSmooth f) (hp : 2 ≤ p) (hk : 0 < k)
    (hc : ∀ y v : Directions n, ⟪y.val,v.val⟫ = 0 →
      ε ≤ normalTest f (p+k-1) 1 (y,v)) (hε : 0 < ε)
    (A : Spheres P a b) (S : Analysis.Flow P (rootDomain n) (Icc 0 T) u)
    (hu : u 0 = fun _ => a) (ht : t ∈ Ico 0 T)
    {v : Directions n} (hv : (x,v) ∈ tangentPairs n) :
    test u t x v ≤ (min (a^2) (a^2*ε))⁻¹ := by
  obtain ⟨s,hs,y,w,hw,hm⟩ := maximum S (Ico_subset_Icc_self ht) hv
  refine (hm t ⟨ht.1,le_rfl⟩ x v hv).trans ?_
  rcases hs.1.eq_or_lt with h|h
  · subst s
    have hW : ⟪y.val,w.val⟫ = 0 := hw
    unfold test Analysis.data
    rw [hu]
    change (a * ⟪w.val,(Short.state (fun _ => a) y.val).2.2 w.val⟫)⁻¹ ≤ _
    rw [Short.state_form _ _ _ _ hW hW]
    have he : form (fun _ => a) y.val w.val w.val = a := by
      simp [form]
    rw [he,← sq]
    exact inv_anti₀ (lt_min (sq_pos_of_pos A.inner) (mul_pos (sq_pos_of_pos A.inner) hε))
      (min_le_left _ _)
  have ht' : s ∈ Ioo 0 T := ⟨h,hs.2.trans_lt ht.2⟩
  have ht'' := Ioo_subset_Icc_self ht'
  obtain ⟨C,hb,hC⟩ := support_model (S.smooth ht'') (fun z => (S.eqn _ ht'' z).1.2)
  let j : Fin n := ⟨0,hn⟩
  have hle := least_axis y C hb hC hn hw
  have hmax (r) (hr : r ∈ Icc 0 s) (z v : Directions n) (hz : (z,v) ∈ tangentPairs n) :=
    (hm r ⟨hr.1,hr.2.trans hs.2⟩ z v hz).trans hle
  have h₀ (z : Directions n) : -1 * P (data (u 0) z.val) ≤ 0 := by simpa [hu] using (A.small z).le
  have hv' : 0 ≤ P (data (u s) y.val) := by
    simpa using S.sign_before (rootDomain_open n) E.smooth E.elliptic h₀ h ht'.2 y
  have hlow := contact_lower y C j E H hf hp hk S ht' hC hb hmax
    (hc y _ (perpendicular C y j)) hv'
  have ha : a ≤ C.s y.val := by rw [hb]; exact (support_bounds E A S hu ht'' y).1.1
  refine hle.trans ?_
  rw [actual_axis y C j hb]
  exact inv_anti₀ (lt_min (sq_pos_of_pos A.inner) (mul_pos (sq_pos_of_pos A.inner) hε))
    ((min_le_right _ _).trans ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ A.inner.le ha 2)
      hε.le).trans hlow))

end InverseForm

end Orlicz.Christoffel
