import Orlicz.RegularityEvolution

/-! # The quotient in Lemma 3.5

At a maximum of Q/D, the gradient of log Q equals the gradient of log D.
We differentiate Q = (Q/D) D to keep the sign of the drift explicit.
-/

noncomputable section
namespace Orlicz.Regularity
open Finset
variable {X : Type} {n : ℕ} {h σ η : X → ℝ} {r : X → Fin n → ℝ} {f : X → ℝ} {ϕ : ℝ → ℝ}

def denom (D : Frame n X) (h : X → ℝ) (ε : ℝ) (x : X) := 1 - ε * D.R h x
def highTest (D : Frame n X) (h σ f : X → ℝ) (ϕ : ℝ → ℝ) (ε : ℝ) (x : X) :=
  Q h σ f ϕ x / denom D h ε x

variable {a b C ε : ℝ}
variable (F : Flow n h σ η r f ϕ)
include F

theorem high_drift (hε : 0 < ε) (hd : ∀ x, 0 < denom F.toFrame h ε x)
    (x : X) (hg : ∀ i, F.G (highTest F.toFrame h σ f ϕ ε) x i = 0) :
    F.Γ h (Q h σ f ϕ) x ≤ 0 := by
  let D := denom F.toFrame h ε
  let u := highTest F.toFrame h σ f ϕ ε
  have hs : F.smooth D := F.sub (F.const 1) (F.mul (F.const ε) F.sR)
  have hu : F.smooth u := F.div F.sQ hs hd
  have he : (fun y => u y * D y) = Q h σ f ϕ :=
    funext fun y => div_mul_cancel₀ _ (hd y).ne'
  apply sum_nonpos
  intro i _
  have hx : F.G (Q h σ f ϕ) x i = -(u x * ε * r x i * F.G h x i) := by
    have hu' := (F.mulD hu hs x i).2.1
    rw [he,show F.G u x i = 0 from hg i] at hu'
    have hD : F.G D x i = -(ε * r x i * F.G h x i) := by
      unfold D denom
      rw [(F.subD (F.const 1) (F.mul (F.const ε) F.sR) x i).2.1,
        (F.constD 1 x i).2.1, (F.mulD (F.const ε) F.sR x i).2.1, (F.constD ε x i).2.1,
        F.radiusGrad]
      ring
    rw [hu',hD]
    ring
  have hp : 0 < u x := div_pos (F.pQ x) (hd x)
  rw [hx]
  have h₁ := mul_nonneg (mul_pos (F.pκ x i) (mul_pos (mul_pos hp hε) (F.pr x i))).le
    (sq_nonneg (F.G h x i))
  linarith only [h₁]

theorem high_contact (hε : 0 < ε) (hd : ∀ x, 0 < denom F.toFrame h ε x)
    (x : X) (hl : 0 ≤ F.L (highTest F.toFrame h σ f ϕ ε) x)
    (hg : ∀ i, F.G (highTest F.toFrame h σ f ϕ ε) x i = 0) :
    0 ≤ denom F.toFrame h ε x * ((n + h x * β ϕ (h x) - 1) * (Q h σ f ϕ x - η x)) +
      ε * F.L (F.R h) x := by
  let D := denom F.toFrame h ε
  let u := highTest F.toFrame h σ f ϕ ε
  have hs : F.smooth D := F.sub (F.const 1) (F.mul (F.const ε) F.sR)
  have hu : F.smooth u := F.div F.sQ hs hd
  have he : (fun y => u y * D y) = Q h σ f ϕ :=
    funext fun y => div_mul_cancel₀ _ (hd y).ne'
  have hg' : F.Γ u D x = 0 := by
    simp [Flow.Γ,show ∀ i, F.G u x i = 0 from hg]
  have hD : F.L D x = -(ε * F.L (F.R h) x) := by
    unfold D denom
    rw [F.Lsub (F.const 1) (F.mul (F.const ε) F.sR), F.Lconst, F.Lscale ε F.sR, zero_sub]
  have h₁ := F.Lmul hu hs x
  rw [he,hg',hD,F.eq_3_7] at h₁
  have h₂ := mul_nonpos_of_nonneg_of_nonpos
    (div_pos (mul_pos (by norm_num : (0:ℝ) < 2) (F.pV x)) (F.ph x)).le
    (high_drift F hε hd x hg)
  have h₃ : 0 ≤ F.L u x * D x := mul_nonneg hl (hd x).le
  have h₄ : u x * D x = Q h σ f ϕ x := congrFun he x
  apply nonneg_of_mul_nonneg_right _ (show 0 < u x from div_pos (F.pQ x) (hd x))
  change 0 ≤ u x * (D x * _ + _)
  rw [← h₄] at h₁ ⊢
  linarith only [h₁,h₂,h₃]

/-- The arithmetic–geometric mean inequality for the radii, in the form
needed before the substitution σ = (Q/D) D / (f ϕ). -/
theorem AMGM (x : X) : (σ x)^((n:ℝ)⁻¹) ≤ (∑ i, r x i) / n := by
  rw [F.det]
  simpa using Real.geom_mean_le_arith_mean univ (fun _ => 1) (r x)
    (fun _ _ => zero_le_one) (by simpa using F.hn) (fun i _ => (F.pr x i).le)

theorem high_bound (K : Coefficients F.toFrame h η r f ϕ C)
    (hε : 0 < ε) (hd : ∀ x, 0 < denom F.toFrame h ε x) (x : X) (hη : 0 ≤ η x)
    (hl : 0 ≤ F.L (highTest F.toFrame h σ f ϕ ε) x)
    (hg : ∀ i, F.G (highTest F.toFrame h σ f ϕ ε) x i = 0) :
    σ x ≤ max 1 (((C*C+C+ε*C)/(ε*C⁻¹) / n)^n) := by
  rcases le_total (σ x) 1 with ht|ht
  · exact ht.trans (le_max_left _ _)
  have hc : 0 < C := zero_lt_one.trans_le K.one
  have hσ := F.pσ x
  have hu := high_contact F hε hd x hl hg
  rw [(lemma_3_1 F x).2.1] at hu
  have hR : 0 ≤ F.R h x := by linarith only [F.pR x,sq_nonneg (h x)]
  have hD : denom F.toFrame h ε x ≤ 1 := sub_le_self _ (mul_nonneg hε.le hR)
  have hq : Q h σ f ϕ x ≤ C * σ x := by
    rw [F.Qeq]
    exact mul_le_mul_of_nonneg_right (K.factor x).2 hσ.le
  have hv : (n + h x * β ϕ (h x) - 1) * (Q h σ f ϕ x - η x) ≤ (C*C+C) * σ x := by
    have e₁ := mul_le_mul (K.upperReaction x).1 hq (F.pQ x).le hc.le
    linarith only [e₁,(K.upperReaction x).2,mul_le_mul_of_nonneg_left ht hc.le]
  have h₁ := (mul_le_mul_of_nonneg_left hv (hd x).le).trans (mul_le_of_le_one_left
    (by positivity : 0 ≤ (C*C+C) * σ x) hD)
  have h₂ := mul_le_mul_of_nonneg_left (K.radial x) (mul_pos hε hσ).le
  have h₃ := mul_le_mul_of_nonneg_right (K.theta x).1
    (mul_nonneg (mul_pos hε hσ).le (sum_nonneg (s:=univ) (fun (i : Fin n) _ => (F.pr x i).le)))
  have h₄ := mul_nonneg (mul_nonneg hε.le hη) hR
  unfold V at hu
  have hsum : (∑ i, r x i) ≤ (C*C+C+ε*C)/(ε*C⁻¹) := by
    apply (le_div_iff₀ (by positivity : 0 < ε*C⁻¹)).mpr
    apply le_of_mul_le_mul_left _ hσ
    linarith only [hu,h₁,h₂,h₃,h₄]
  have hn : 0 < (n:ℝ) := by exact_mod_cast F.hn
  have hb := (AMGM F x).trans (div_le_div_of_nonneg_right hsum hn.le)
  have hp := pow_le_pow_left₀ (Real.rpow_nonneg hσ.le _) hb n
  rw [← Real.rpow_mul_natCast hσ.le, inv_mul_cancel₀ hn.ne', Real.rpow_one] at hp
  exact hp.trans (le_max_right _ _)

theorem lemma_3_5 (ha : 0 < a) (hb : 0 < b)
    (hC : ∀ x, h x ∈ Set.Icc a b ∧ η x ∈ Set.Icc a b) :
    ∃ d : ℝ, 0 < d ∧ ∀ x, σ x ≤ d := by
  obtain ⟨C,K⟩ := F.compact ha hb hC
  have hc : 0 < C := zero_lt_one.trans_le K.one
  let ε := 1/(2*C)
  have hε : 0 < ε := by unfold ε; positivity
  let D := denom F.toFrame h ε
  have h₀ (x) : 1/2 ≤ D x := by
    have he : ε*C = 1/2 := by unfold ε; field_simp
    unfold D denom
    linarith only [he,mul_le_mul_of_nonneg_left (K.rho x) hε.le]
  have hd (x) : 0 < D x := lt_of_lt_of_le (by norm_num) (h₀ x)
  let u := highTest F.toFrame h σ f ϕ ε
  have hs : F.smooth u := F.div F.sQ (F.sub (F.const 1) (F.mul (F.const ε) F.sR)) hd
  let d := max 1 (((C*C+C+ε*C)/(ε*C⁻¹) / n)^n)
  have hd' : 0 < d := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨_,m,hi⟩ := F.initial hs
  let M := max m (2*C*d)
  have hM : 0 < M := lt_of_lt_of_le (by positivity : 0 < 2*C*d) (le_max_right _ _)
  refine ⟨C*M, mul_pos hc hM, fun y => ?_⟩
  obtain ⟨x,hxy,hx⟩ := F.atMax hs y
  have hm : u x ≤ M := by
    rcases hx with hx|hx
    · exact (hi x hx).2.trans (le_max_left _ _)
    have hl := high_bound F K hε hd x (ha.le.trans (hC x).2.1) hx.1 hx.2
    apply le_trans _ (le_max_right _ _)
    apply (div_le_iff₀ (hd x)).mpr
    rw [F.Qeq]
    have he := mul_le_mul (K.factor x).2 hl (F.pσ x).le hc.le
    change _ ≤ C*d at he
    have hu := mul_le_mul_of_nonneg_left (h₀ x) (by positivity : 0 ≤ 2*C*d)
    exact he.trans (by linarith only [hu])
  have hR : 0 ≤ F.R h y := by linarith only [F.pR y,sq_nonneg (h y)]
  have hD : D y ≤ 1 := sub_le_self _ (mul_nonneg hε.le hR)
  have hq : Q h σ f ϕ y ≤ M := ((div_le_iff₀ (hd y)).mp (hxy.trans hm)).trans
    (mul_le_of_le_one_right hM.le hD)
  rw [F.Qeq] at hq
  exact (inv_mul_le_iff₀ hc).mp ((mul_le_mul_of_nonneg_right (K.factor y).1 (F.pσ y).le).trans hq)

end Orlicz.Regularity
