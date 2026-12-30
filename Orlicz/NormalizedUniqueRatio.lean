import Orlicz.NormalizedUniqueEntropy

/-! # The difference of the normalization factors in the ratio equation -/

noncomputable section

open Set Filter Topology MeasureTheory ConvexBody
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace Orlicz.Nonlocal

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 650000

variable {n : ℕ} {a b t T U : ℝ} {μ : Measure (Directions n)} {f : Profile n}
  {ϕ Φ : ℝ → ℝ} {Y Z : ℝ → Surface n} {u v : Directions n}

variable {B L : ℝ}

def quotient (Y Z : ℝ → Surface n) (t : ℝ) (u : Directions n) :=
  (Y t).h u / (Z t).h u

theorem quotient_pos (Y Z : ℝ → Surface n) (t : ℝ) (u : Directions n) :
    0 < quotient Y Z t u := div_pos ((Y t).pos u) ((Z t).pos u)

private theorem Slab.slab_height (H : Slab μ f ϕ T Y) (ht : a ∈ Ico 0 T) :
    ContinuousOn (fun p : ℝ × Directions n => (Y p.1).h p.2) (Symmetry.slab n a) := by
  have hh := Symmetry.height_continuous (X:=H.solutionPath) H.solutionSmooth (T:=a) ht
  simp only [Path.h,solutionPath] at hh
  exact hh

theorem Slab.quotient_cont (H : Slab μ f ϕ T Y) (K : Slab μ f ϕ U Z)
    (ht : a ∈ Ico 0 T) (hu : a ∈ Ico 0 U) :
    ContinuousOn (quotient Y Z).uncurry (Symmetry.slab n a) :=
  (H.slab_height ht).div
    (K.slab_height hu) (fun p _ => ((Z p.1).pos p.2).ne')

private theorem contact {M N : Surface n} (ha : 0 < a)
    (h : ∀ w, M.h w ≤ a * N.h w) (he : M.h u = a * N.h u) :
    M.σ u ≤ a ^ n * N.σ u := by
  let R := fun i => a * N.radii u i
  have hc : ∀ w, M.h w - a * N.h w ≤ M.h u - a * N.h u := by
    rw [he, sub_self]
    exact fun w => sub_nonpos.mpr (h w)
  have hr (i : Fin n) : M.radii u (Tuple.sort (M.radii u) i) ≤ R (Tuple.sort R i) := by
    have hh := (M.principal u).compare ((N.principal u).scale ha) hc i
    rw [he,sub_self,add_zero] at hh
    exact hh
  rw [← M.density,← N.density,← pk_scale,← pk_perm n (M.radii u) (Tuple.sort (M.radii u)),
    ← pk_perm n R (Tuple.sort R)]
  exact pk_mono _ (fun _ => ((M.principal _).1 _).le) hr

private theorem scalar {x y d D F p q : ℝ} (η ζ : ℝ)
    (hx : 0 < x) (hy : x ≤ y) (hd : 0 < d) (hF : 0 < F) (hp : 0 < p)
    (hD : D ≤ (y/x)^n * d) (hL : 0 ≤ L)
    (hl : y^n * p - x^n * q ≤ L * (y-x)) (hB : F*d*y / x^n ≤ B) :
    ((F*y*p*D - η*y) * x - y * (F*x*q*d - ζ*x)) / x^2 ≤
      B*L*(y/x-1) + (ζ-η)*(y/x) := by
  have hy' := hx.trans_le hy
  have hr : 0 ≤ y/x-1 := sub_nonneg.mpr ((one_le_div hx).mpr hy)
  rw [← sub_le_iff_le_add]
  calc
    _ = y/x * F * p * D - y/x * F * q * d := by field_simp; ring
    _ ≤ y/x * F * p * ((y/x)^n * d) - y/x * F * q * d :=
      sub_le_sub (mul_le_mul_of_nonneg_left hD (by positivity)) le_rfl
    _ = (F*d*y / x^n) / x * (y^n*p - x^n*q) := by rw [div_pow]; field_simp
    _ ≤ (F*d*y / x^n) / x * (L * (y-x)) :=
      mul_le_mul_of_nonneg_left hl (by positivity)
    _ = (F*d*y / x^n) * L * (y/x-1) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB hL) hr

private theorem coefficients (H : Slab μ f ϕ T Y) (K : Slab μ f ϕ U Z)
    (hn : 0 < n) (ht : a ∈ Ico 0 T) (hu : a ∈ Ico 0 U) :
    ∃ B, 0 ≤ B ∧ ∀ t ∈ Icc 0 a, ∀ w,
      f w * (Z t).σ w * (Y t).h w / ((Z t).h w)^n ≤ B := by
  have hσ := Symmetry.slab_continuous (K.solutionSmooth.det_cont hn) hu
    (g:=fun t u => (Z t).σ u) (fun _ => rfl)
  have hc := (((f.continuous.comp continuous_snd).continuousOn.mul hσ).mul
    (H.slab_height ht)).div
    ((K.slab_height hu).pow n)
    (fun p _ => (pow_pos ((Z p.1).pos p.2) n).ne')
  obtain ⟨B,hB⟩ := (Symmetry.slab_compact n a).exists_bound_of_continuousOn hc
  refine ⟨max 0 B,le_max_left _ _,fun t hta w => ?_⟩
  exact ((le_abs_self _).trans (hB (t,w) ⟨hta,trivial⟩)).trans (le_max_right _ _)

private theorem lipschitz (H : Slab μ f ϕ T Y) (K : Slab μ f ϕ U Z)
    (P : Speed ϕ) (ht : a ∈ Ico 0 T) (hu : a ∈ Ico 0 U) :
    ∃ L, 0 ≤ L ∧ ∀ t ∈ Icc 0 a, ∀ w, (Z t).h w ≤ (Y t).h w →
      (Y t).h w ^ n * ϕ ((Y t).h w) - (Z t).h w ^ n * ϕ ((Z t).h w) ≤
        L * ((Y t).h w - (Z t).h w) := by
  let S (X : ℝ → Surface n) := (fun p : ℝ × Directions n => (X p.1).h p.2) '' Symmetry.slab n a
  have hc : IsCompact (S Y ∪ S Z) :=
    ((Symmetry.slab_compact n a).image_of_continuousOn
      (H.slab_height ht)).union
        ((Symmetry.slab_compact n a).image_of_continuousOn
          (K.slab_height hu))
  let g := fun s : ℝ => s^n * ϕ s
  have hs : LocallyLipschitzOn (S Y ∪ S Z) g := by
    intro x hx
    have hp : 0 < x := by
      rcases hx with ⟨p,_,rfl⟩ | ⟨p,_,rfl⟩
      · exact (Y _).pos _
      exact (Z _).pos _
    have hd : ContDiffAt ℝ 1 g x :=
      (contDiffAt_id.pow n).mul ((P.smooth.contDiffAt (Ioi_mem_nhds hp)).of_le (by simp))
    obtain ⟨B,V,hV,h⟩ := hd.exists_lipschitzOnWith
    exact ⟨B,V,mem_nhdsWithin_of_mem_nhds hV,h⟩
  obtain ⟨L,hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hc hs
  refine ⟨L,by positivity,?_⟩
  intro t hta w h
  have hm (X : ℝ → Surface n) : (X t).h w ∈ S X := ⟨(t,w),⟨hta,trivial⟩,rfl⟩
  have he := hL.dist_le_mul _ (.inl (hm Y)) _ (.inr (hm Z))
  rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h)] at he
  exact (le_abs_self _).trans he

theorem Slab.quotient_derivative [IsFiniteMeasure μ] (H : Slab μ f ϕ T Y)
    (K : Slab μ f ϕ U Z) (hn : 0 < n) (d : Datum f μ) (P : Speed ϕ)
    (h₀ : (Y 0).K = (Z 0).K) (ht : a ∈ Ico 0 T) (hu : a ∈ Ico 0 U) :
    ∃ C, 0 ≤ C ∧ ∀ t ∈ Icc 0 a, ∀ w,
      (∀ v, quotient Y Z t v ≤ quotient Y Z t w) →
      1 ≤ quotient Y Z t w ∧
        ∃ b, HasDerivWithinAt (fun z => quotient Y Z z w) b (Icc 0 a) t ∧
          b ≤ C * (quotient Y Z t w - 1) +
            (zeta μ ϕ (Z t) - zeta μ ϕ (Y t)) * quotient Y Z t w := by
  obtain ⟨B,hB,hb⟩ := coefficients H K hn ht hu
  obtain ⟨L,hL,hl⟩ := lipschitz H K P ht hu
  have hT : Icc 0 a ⊆ Ico 0 T := fun _ h => ⟨h.1,h.2.trans_lt ht.2⟩
  have hU : Icc 0 a ⊆ Ico 0 U := fun _ h => ⟨h.1,h.2.trans_lt hu.2⟩
  refine ⟨B*L,mul_nonneg hB hL,fun t hta w hm => ?_⟩
  obtain ⟨v,hv⟩ := H.crossing K d P h₀ (hT hta) (hU hta)
  have hr : 1 ≤ quotient Y Z t w := ((one_le_div ((Z t).pos v)).mpr hv).trans (hm v)
  have hx := (Z t).pos w
  have hy := (one_le_div hx).mp hr
  have hd := contact (M:=Y t) (N:=Z t) (u:=w) (quotient_pos Y Z t w)
    (fun p => (div_le_iff₀ ((Z t).pos p)).mp (hm p)) (div_mul_cancel₀ _ hx.ne').symm
  have hh := ((H.equation t (hT hta) w).mono hT).div
    ((K.equation t (hU hta) w).mono hU) hx.ne'
  exact ⟨hr,_,hh,scalar _ _ hx hy ((Z t).sigma_pos _) (d.pos w) (P.pos _ ((Y t).pos w))
    hd hL (hl t hta w hy) (hb t hta w)⟩

end Orlicz.Nonlocal
