import Orlicz.NormalizedUniqueRatio

/-! # Uniqueness for the normalized support equation

Take the product of the support ratio in one direction and the reciprocal
ratio in a second direction. The two normalization terms in its time
derivative cancel. At a spatial maximum both factors are at least one,
by conservation of the integral of a primitive of 1/ϕ.
-/

noncomputable section

open Set Filter Topology MeasureTheory ConvexBody
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace Orlicz.Nonlocal

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 650000

variable {n : ℕ} {a b t T U : ℝ} {μ : Measure (Directions n)} {f : Profile n}
  {ϕ Φ : ℝ → ℝ} {Y Z : ℝ → Surface n} {u v : Directions n}

private theorem product_bound {x y dx dy C D η ζ : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hdx : dx ≤ C*(x-1) + (ζ-η)*x) (hdy : dy ≤ D*(y-1) + (η-ζ)*y) :
    dx*y + x*dy ≤ (C+D)*(x*y-1) := by
  calc
    _ ≤ (C*(x-1) + (ζ-η)*x)*y + x*(D*(y-1) + (η-ζ)*y) :=
      add_le_add (mul_le_mul_of_nonneg_right hdx (zero_le_one.trans hy))
        (mul_le_mul_of_nonneg_left hdy (zero_le_one.trans hx))
    _ = C*(x*y-y) + D*(x*y-x) := by ring
    _ ≤ C*(x*y-1) + D*(x*y-1) :=
      add_le_add (mul_le_mul_of_nonneg_left (sub_le_sub_left hy _) hC)
        (mul_le_mul_of_nonneg_left (sub_le_sub_left hx _) hD)
    _ = _ := (add_mul _ _ _).symm

variable [IsFiniteMeasure μ]

theorem Slab.compare (H : Slab μ f ϕ T Y) (K : Slab μ f ϕ U Z)
    (hn : 0 < n) (d : Datum f μ) (P : Speed ϕ) (h₀ : (Y 0).K = (Z 0).K)
    (ht : a ∈ Ico 0 T) (hu : a ∈ Ico 0 U) (u : Directions n) :
    (Y a).h u ≤ (Z a).h u := by
  let S := Directions n × Directions n
  let q (t : ℝ) (p : S) := quotient Y Z t p.1 * quotient Z Y t p.2
  obtain ⟨C,hC,h₁⟩ := H.quotient_derivative K hn d P h₀ ht hu
  obtain ⟨D,hD,h₂⟩ := K.quotient_derivative H hn d P h₀.symm hu ht
  have hc : ContinuousOn q.uncurry (Icc 0 a ×ˢ univ) := by
    have hl := (H.quotient_cont K ht hu).comp
      (f:=fun p : ℝ × S => (p.1,p.2.1))
      (continuous_fst.prodMk continuous_snd.fst).continuousOn
      (s:=Icc 0 a ×ˢ univ) (fun _ hp => ⟨hp.1,trivial⟩)
    have hr := (K.quotient_cont H hu ht).comp
      (f:=fun p : ℝ × S => (p.1,p.2.2))
      (continuous_fst.prodMk continuous_snd.snd).continuousOn
      (s:=Icc 0 a ×ˢ univ) (fun _ hp => ⟨hp.1,trivial⟩)
    exact hl.mul hr
  have hi (p : S) : q 0 p ≤ 1 := by
    have h : (Y 0).h = (Z 0).h := congrArg supp h₀
    unfold q
    rw [quotient,quotient,h,div_self ((Z 0).pos _).ne',div_self ((Z 0).pos _).ne',one_mul]
  obtain ⟨v,hv⟩ := K.crossing H d P h₀.symm hu ht
  have hy : 1 ≤ quotient Z Y a v := (one_le_div ((Y a).pos v)).mpr hv
  apply (div_le_one ((Z a).pos u)).mp
  refine (le_mul_of_one_le_right (quotient_pos Y Z a u).le hy).trans ?_
  refine Symmetry.weighted_maximum (C:=C+D) hc hi ht.1 ?_ (u,v)
  intro t hta p hm _
  have hx (w) : quotient Y Z t w ≤ quotient Y Z t p.1 :=
    le_of_mul_le_mul_right (hm (w,p.2)) (quotient_pos Z Y t p.2)
  have hy' (w) : quotient Z Y t w ≤ quotient Z Y t p.2 :=
    le_of_mul_le_mul_left (hm (p.1,w)) (quotient_pos Y Z t p.1)
  obtain ⟨hxx,dx,hdx,hbx⟩ := h₁ t hta p.1 hx
  obtain ⟨hyy,dy,hdy,hby⟩ := h₂ t hta p.2 hy'
  exact ⟨_,hdx.mul hdy,product_bound hxx hyy hC hD hbx hby⟩

theorem unique (hn : 0 < n) (d : Datum f μ) (P : Speed ϕ) : Unique μ f ϕ := by
  intro T U Y Z H K h₀ t ht hu
  apply ConvexBody.eq_iff_forall_innerSupportFun_sphere_eq.mpr
  exact fun u => le_antisymm (H.compare K hn d P h₀ ht hu u)
    (K.compare H hn d P h₀.symm hu ht u)

end Orlicz.Nonlocal
