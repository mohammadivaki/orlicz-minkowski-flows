import Orlicz.SymmetryRotation

/-! # The differential inequality for the ratio of the two supports

At a spatial maximum the normalization terms cancel. The only
zero-order estimate needed is a Lipschitz bound on sⁿϕ(s).
-/

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace Orlicz

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 600000

variable {n : ℕ} {a b t T : ℝ} {f : Profile n} {ϕ : ℝ → ℝ}
    {X : Path n} {μ : Measure (Directions n)} {G : Symmetry n}
    {u : Directions n} {M : Surface n} {R : Ambient n ≃ₗᵢ[ℝ] Ambient n}

open Newton (sphereIso)

namespace Symmetry

variable {B L : ℝ}

theorem scalar_velocity {x y d D F p q : ℝ} (η : ℝ)
    (hx : 0 < x) (hy : x < y) (hd : 0 < d) (hF : 0 < F) (hp : 0 < p)
    (hD : D ≤ (y/x)^n * d) (hL : 0 ≤ L)
    (hl : y^n * p - x^n * q ≤ L * (y-x)) (hB : F*d*y / x^n ≤ B) :
    ((F*y*p*D - η*y) * x - y * (F*x*q*d - η*x)) / x^2 ≤
      B*L*(y/x-1) := by
  have hy' := hx.trans hy
  have hr : 0 < y/x-1 := sub_pos.mpr ((one_lt_div hx).mpr hy)
  calc
    _ = y/x * F * p * D - y/x * F * q * d := by field_simp; ring
    _ ≤ y/x * F * p * ((y/x)^n * d) - y/x * F * q * d :=
      sub_le_sub (mul_le_mul_of_nonneg_left hD (by positivity)) le_rfl
    _ = (F*d*y / x^n) / x * (y^n*p - x^n*q) := by rw [div_pow]; field_simp
    _ ≤ (F*d*y / x^n) / x * (L * (y-x)) :=
      mul_le_mul_of_nonneg_left hl (by positivity)
    _ = (F*d*y / x^n) * L * (y/x-1) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB hL) hr.le

def ratio (X : Path n) (R : Ambient n ≃ₗᵢ[ℝ] Ambient n) (t : ℝ) (u : Directions n) :=
  X.h t (sphereIso R u) / X.h t u

theorem derivative (H : X.Evolution f ϕ) (A : Orlicz.Speed ϕ)
    (hp : ∀ u, 0 < f u) (hf : ∀ u, f (sphereIso R u) = f u)
    (ht : t ∈ X.D) (hm : ∀ w, ratio X R t w ≤ ratio X R t u)
    (hr : 1 < ratio X R t u) (hL : 0 ≤ L)
    (hl : ∀ w v : Directions n, X.h t w ≤ X.h t v →
      X.h t v ^ n * ϕ (X.h t v) - X.h t w ^ n * ϕ (X.h t w) ≤
        L * (X.h t v - X.h t w))
    (hB : f u * (X.M t).σ u * X.h t (sphereIso R u) / (X.h t u)^n ≤ B) :
    ∃ d : ℝ, HasDerivWithinAt (fun z => ratio X R z u) d X.D t ∧
      d ≤ B*L*(ratio X R t u-1) := by
  have hx := (X.M t).pos u
  have hy := (one_lt_div hx).mp hr
  have he (w) : X.h t (sphereIso R w) ≤ ratio X R t u * X.h t w :=
    (div_le_iff₀ ((X.M t).pos w)).mp (hm w)
  have hd := density_at_contact (M:=X.M t) (u:=u) (R:=R) (zero_lt_one.trans hr) he
    (div_mul_cancel₀ _ hx.ne').symm
  have hh := (H.equation t ht (sphereIso R u)).div (H.equation t ht u) hx.ne'
  refine ⟨_,hh,?_⟩
  unfold Path.v velocity
  rw [hf]
  exact scalar_velocity _ hx hy ((X.M t).sigma_pos u) (hp u)
    (A.pos _ ((X.M t).pos _)) hd hL (hl _ _ hy.le) hB

end Symmetry

end Orlicz
