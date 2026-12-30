import Orlicz.RegularityEvolution

/-! # Lower bound for the product of the principal radii -/

noncomputable section
namespace Orlicz.Regularity
open Finset
variable {X : Type} {n : ℕ} {h σ η : X → ℝ} {r : X → Fin n → ℝ} {f : X → ℝ} {ϕ : ℝ → ℝ}

def lowTest (D : Frame n X) (h σ f : X → ℝ) (ϕ : ℝ → ℝ) (A : ℝ) (x : X) :=
  Real.log (V h σ f ϕ x) - A * D.R h x

variable {a b C : ℝ}
variable (F : Flow n h σ η r f ϕ)
include F

theorem low_evolution (A : ℝ) (x : X) :
    F.L (lowTest F.toFrame h σ f ϕ A) x =
      V h σ f ϕ x * (∑ i, κ r x i * (F.G (V h σ f ϕ) x i / V h σ f ϕ x)^2) +
      β ϕ (h x) * V h σ f ϕ x + V h σ f ϕ x * T r x -
      η x * (n + h x * β ϕ (h x)) -
      A * σ x * ((n+1 : ℝ) * h x * θ h f ϕ x + F.mixed h f ϕ x) +
      A * V h σ f ϕ x * (∑ i, r x i) + A * η x * (2 * F.R h x) := by
  have he := lemma_3_1 F x
  have hp := F.pV x
  unfold lowTest
  rw [F.Lsub (F.log F.sV F.pV) (F.mul (F.const A) F.sR), F.Lscale A F.sR,
    F.Llog F.sV F.pV, he.2.1,he.2.2]
  have hv : V h σ f ϕ x = θ h f ϕ x * σ x := rfl
  field_simp
  rw [hv]
  ring

theorem low_min (K : Coefficients F.toFrame h η r f ϕ C)
    (ha : 0 < a) (A : ℝ) (hA : 0 < A) (he : A * a^3 = C+1)
    (x : X) (hh : a ≤ h x) (hη : a ≤ η x)
    (hmin : F.L (lowTest F.toFrame h σ f ϕ A) x ≤ 0) :
    1 / ((1 + A) * C) ≤ σ x := by
  rw [low_evolution F] at hmin
  have hc : 0 < C := zero_lt_one.trans_le K.one
  have hσ := F.pσ x
  have hV := F.pV x
  have hp : a^3 ≤ η x * (2 * F.R h x) := by
    rw [show a^3 = a * a^2 by ring]
    exact mul_le_mul hη ((pow_le_pow_left₀ ha.le hh 2).trans (F.pR x)) (sq_nonneg _) (ha.trans_le hη).le
  have h₁ := mul_le_mul_of_nonneg_left hp hA.le
  rw [he] at h₁
  have h₂ : -(β ϕ (h x) * V h σ f ϕ x) ≤ C * σ x := by
    rw [V,← mul_assoc,← neg_mul]
    exact mul_le_mul_of_nonneg_right (K.slope x) hσ.le
  have h₃ := mul_le_mul_of_nonneg_left (K.radial x) (mul_pos hA hσ).le
  have h₄ := mul_nonneg hV.le (sum_nonneg (s:=univ) (fun (i : Fin n) _ =>
    mul_nonneg (F.pκ x i).le (sq_nonneg (F.G (V h σ f ϕ) x i / V h σ f ϕ x))))
  have h₅ : 0 ≤ V h σ f ϕ x * T r x :=
    mul_nonneg hV.le (sum_nonneg fun i _ => (F.pκ x i).le)
  have h₆ := mul_nonneg (mul_pos hA hV).le (sum_nonneg (s:=univ) (fun (i : Fin n) _ => (F.pr x i).le))
  apply (div_le_iff₀ (by positivity : 0 < (1+A)*C)).mpr
  linarith only [hmin, h₁,h₂,h₃,h₄,h₅,h₆,K.lowerReaction x]

theorem lemma_3_4 (ha : 0 < a) (hb : 0 < b)
    (hC : ∀ x, h x ∈ Set.Icc a b ∧ η x ∈ Set.Icc a b) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, c ≤ σ x := by
  obtain ⟨C,K⟩ := F.compact ha hb hC
  have hc : 0 < C := zero_lt_one.trans_le K.one
  let A := (C+1)/a^3
  have hA : 0 < A := by unfold A; positivity
  have he : A * a^3 = C+1 := div_mul_cancel₀ _ (by positivity)
  let c := 1/((1+A)*C)
  have hp : 0 < c := by unfold c; positivity
  let u := lowTest F.toFrame h σ f ϕ A
  have hs : F.smooth u := F.sub (F.log F.sV F.pV) (F.mul (F.const A) F.sR)
  obtain ⟨m,_,hi⟩ := F.initial hs
  let M := min m (Real.log (C⁻¹ * c) - A * C)
  refine ⟨Real.exp M / C, by positivity, fun y => ?_⟩
  obtain ⟨x,hxy,hx⟩ := F.atMin hs y
  have hm : M ≤ u x := by
    rcases hx with hx|hx
    · exact (min_le_left _ _).trans (hi _ hx).1
    have hl := low_min F K ha A hA he x (hC x).1.1 (hC x).2.1 hx
    exact (min_le_right _ _).trans (sub_le_sub
      (Real.log_le_log (mul_pos (inv_pos.mpr hc) hp)
        (mul_le_mul (K.theta x).1 hl hp.le (F.pθ x).le))
      (mul_le_mul_of_nonneg_left (K.rho x) hA.le))
  have hr : 0 ≤ F.R h y := by linarith only [F.pR y,sq_nonneg (h y)]
  have hg := (Real.le_log_iff_exp_le (F.pV y)).mp
    ((hm.trans hxy).trans (sub_le_self _ (mul_nonneg hA.le hr)))
  apply (div_le_iff₀ hc).mpr
  rw [mul_comm (σ y)]
  exact hg.trans (mul_le_mul_of_nonneg_right (K.theta y).2 (F.pσ y).le)

end Orlicz.Regularity
