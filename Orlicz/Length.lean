import Orlicz.Motion
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
noncomputable section
open Set Filter Topology MeasureTheory ConvexBody
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
namespace Orlicz
variable {n : ℕ}


theorem monotone_tail_limit {p : ℝ → ℝ} {a l : ℝ} {t : ℕ → ℝ}
    (hm : MonotoneOn p (Ici a)) (ht : Tendsto t atTop atTop)
    (hl : Tendsto (p ∘ t) atTop (𝓝 l)) : Tendsto p atTop (𝓝 l) := by
  let q := fun x => p (max a x)
  have hq : Monotone q := fun _ _ h => hm (mem_Ici.mpr (le_max_left _ _)) (mem_Ici.mpr (le_max_left _ _)) (max_le_max le_rfl h)
  have he : q =ᶠ[atTop] p := (eventually_ge_atTop a).mono fun _ h => congrArg p (max_eq_right h)
  exact ((tendsto_iff_tendsto_subseq_of_monotone hq ht).mpr (hl.congr' (he.comp_tendsto ht).symm)).congr' he

/-- Scalar form of the length estimate in [2, §6]. The limiting energy
may be reached in finite time. In that case the velocity vanishes on the tail. -/
theorem length_estimate {p q E D V G : ℝ → ℝ} {l e c C θ B : ℝ} {t : ℕ → ℝ}
    (ht : Tendsto t atTop atTop) (hp : Tendsto (p ∘ t) atTop (𝓝 l))
    (hE : Tendsto (E ∘ t) atTop (𝓝 e))
    (hd : ∀ x ∈ Ici (0:ℝ), HasDerivWithinAt E (D x) (Ici 0) x)
    (hd₀ : ∀ x ∈ Ici (0:ℝ), 0 ≤ D x)
    (hq : ∀ x ∈ Ici (0:ℝ), HasDerivWithinAt p (q x) (Ici 0) x)
    (hc : 0 < c) (hC : 0 < C) (hθ : 0 < θ) (hB : 0 ≤ B)
    (hang : ∀ x ∈ Ici (0:ℝ), c * G x * V x ≤ D x)
    (hb : ∀ x ∈ Ici (0:ℝ), |q x| ≤ B * V x) (hv : ∀ x ∈ Ici (0:ℝ), 0 ≤ V x)
    (hz : ∀ x ∈ Ici (0:ℝ), D x = 0 → q x = 0)
    (hls : ∀ᶠ x in atTop, (e - E x) ^ (1-θ) ≤ C * G x) :
    Tendsto p atTop (𝓝 l) := by
  have hm := Path.monotone (convex_Ici _) hd hd₀
  have hlim := monotone_tail_limit hm ht hE
  have hle (x) (hx : x ∈ Ici (0:ℝ)) : E x ≤ e :=
    ge_of_tendsto hlim ((eventually_ge_atTop x).mono fun _ hy => hm hx (le_trans hx hy) hy)
  by_cases hh : ∃ a ∈ Ici (0:ℝ), E a = e
  · obtain ⟨a,ha,he⟩ := hh
    apply monotone_tail_limit (a := a+1) _ ht hp
    have hsub : Ici (a+1) ⊆ Ici 0 := Ici_subset_Ici.mpr (le_trans ha (le_add_of_nonneg_right zero_le_one))
    apply Path.monotone (convex_Ici _) (fun x hx => (hq x (hsub hx)).mono hsub)
    intro x hx
    have hx' : a < x := lt_of_lt_of_le (lt_add_one a) hx
    have heq : E =ᶠ[𝓝 x] fun _ => e := by
      filter_upwards [Ioi_mem_nhds hx'] with y hy
      change a < y at hy
      have hy₀ : y ∈ Ici (0:ℝ) := mem_Ici.mpr ((mem_Ici.mp ha).trans hy.le)
      exact le_antisymm (hle y hy₀) (he.ge.trans (hm ha hy₀ hy.le))
    have hder := (hd _ (hsub hx)).hasDerivAt (Ici_mem_nhds (lt_of_le_of_lt ha hx'))
    have : D x = 0 := (hder.congr_of_eventuallyEq heq.symm).unique (hasDerivAt_const _ _)
    exact (hz _ (hsub hx) this).ge
  push Not at hh
  obtain ⟨a,ha⟩ := eventually_atTop.1 (hls.and (eventually_ge_atTop 0))
  have hsub : Ici a ⊆ Ici 0 := fun _ h => (ha _ h).2
  let m := B * C / (θ*c)
  let F := fun x => (e - E x)^θ
  have hF : Tendsto F atTop (𝓝 0) := by
    simpa [F,Real.zero_rpow hθ.ne'] using
      ((tendsto_const_nhds (x := e)).sub hlim).rpow_const (Or.inr hθ.le)
  have hm' : MonotoneOn (fun x => p x - m * F x) (Ici a) := by
    have hf (x) (hx : x ∈ Ici a) : 0 < e - E x :=
      sub_pos.mpr (lt_of_le_of_ne (hle x (hsub hx)) (hh x (hsub hx)))
    have hd' (x) (hx : x ∈ Ici a) := ((hq x (hsub hx)).sub
      ((((hd x (hsub hx)).const_sub e).rpow_const (p := θ)
        (Or.inl (hf x hx).ne')).const_mul m)).mono hsub
    apply Path.monotone (convex_Ici _) hd'
    intro x hx
    have H := hsub hx
    let r := (e - E x)^(1-θ)
    have hr : 0 < r := Real.rpow_pos_of_pos (hf x hx) _
    have h₁ : r * V x * c ≤ C * D x := by
      calc
        _ ≤ C * G x * V x * c := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (ha x hx).1 (hv x H)) hc.le
        _ = C * (c * G x * V x) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hang x H) hC.le
    have h₂ : |q x| * (r*c) ≤ B*C*D x := by
      apply (mul_le_mul_of_nonneg_right (hb x H) (mul_nonneg hr.le hc.le)).trans
      linarith only [mul_le_mul_of_nonneg_left h₁ hB]
    have h₃ : (e-E x)^(θ-1) = r⁻¹ := by
      rw [show θ-1 = -(1-θ) by ring,Real.rpow_neg (hf x hx).le]
    have h₄ : m * (-D x * θ * (e-E x)^(θ-1)) = -(B*C*D x/(r*c)) := by
      rw [h₃]
      unfold m
      field_simp
    rw [h₄,sub_neg_eq_add]
    exact neg_le_iff_add_nonneg'.mp ((neg_le_abs _).trans ((le_div_iff₀ (mul_pos hr hc)).mpr h₂))
  have hl := monotone_tail_limit hm' ht (show Tendsto ((fun x => p x - m * F x) ∘ t) atTop (𝓝 l) by
    simpa [Function.comp_def] using hp.sub ((hF.comp ht).const_mul m))
  simpa only [sub_add_cancel,mul_zero,add_zero] using hl.add (hF.const_mul m)
end Orlicz
