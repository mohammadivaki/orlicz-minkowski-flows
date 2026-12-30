import Orlicz.RegularityCoefficients

/-! # Lemma 3.1 and (3.7) -/

noncomputable section
namespace Orlicz.Regularity
open Finset
variable {X : Type} {n : ℕ} {h σ η : X → ℝ} {r : X → Fin n → ℝ} {f : X → ℝ} {ϕ : ℝ → ℝ}
namespace Flow
variable (F : Flow n h σ η r f ϕ)
include F

variable {u v : X → ℝ}
theorem atMax (hu : F.smooth u) (y : X) :
    ∃ x, u y ≤ u x ∧ (x ∈ F.init ∨ (0 ≤ F.L u x ∧ ∀ i, F.G u x i = 0)) := by
  obtain ⟨x,hx,he⟩ := F.maximum hu y
  refine ⟨x,hx,he.imp_right fun h' => ⟨?_, fun i => (h'.2 i).1⟩⟩
  exact sub_nonneg.mpr (le_trans (mul_nonpos_of_nonneg_of_nonpos (F.pV x).le
    (sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (F.pκ x i).le (h'.2 i).2)) h'.1)

theorem atMin (hu : F.smooth u) (y : X) :
    ∃ x, u x ≤ u y ∧ (x ∈ F.init ∨ F.L u x ≤ 0) := by
  obtain ⟨x,hx,he⟩ := F.minimum hu y
  refine ⟨x,hx,he.imp_right fun h' => ?_⟩
  exact sub_nonpos.mpr (h'.1.trans (mul_nonneg (F.pV x).le
    (sum_nonneg fun i _ => mul_nonneg (F.pκ x i).le (h'.2 i))))

theorem Lconst (a : ℝ) (x : X) : F.L (fun _ => a) x = 0 := by
  simp [L, (F.constD a x ⟨0,F.hn⟩).1, fun i => (F.constD a x i).2.2]

theorem Lsub (hu : F.smooth u) (hv : F.smooth v) (x : X) :
    F.L (fun y => u y - v y) x = F.L u x - F.L v x := by
  simp only [L, (F.subD hu hv x ⟨0,F.hn⟩).1, fun i => (F.subD hu hv x i).2.2,
    mul_sub, sum_sub_distrib]
  ring

theorem Lmul (hu : F.smooth u) (hv : F.smooth v) (x : X) :
    F.L (fun y => u y * v y) x = F.L u x * v x + u x * F.L v x -
    2 * V h σ f ϕ x * F.Γ u v x := by
  have he : (∑ i, κ r x i * F.H (fun y => u y * v y) x i) =
      (∑ i, κ r x i * F.H u x i) * v x + 2 * F.Γ u v x +
      u x * (∑ i, κ r x i * F.H v x i) := by
    rw [Γ, sum_mul, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [(F.mulD hu hv x i).2.2]
    ring
  unfold L
  rw [he,(F.mulD hu hv x ⟨0,F.hn⟩).1]
  ring

theorem Lscale (a : ℝ) (hu : F.smooth u) (x : X) :
    F.L (fun y => a * u y) x = a * F.L u x := by
  rw [F.Lmul (F.const a) hu, F.Lconst]
  simp [Γ, fun i => (F.constD a x i).2.1]

theorem Llog (hu : F.smooth u) (hp : ∀ y, 0 < u y) (x : X) :
    F.L (fun y => Real.log (u y)) x = F.L u x / u x +
    V h σ f ϕ x * ∑ i, κ r x i * (F.G u x i / u x)^2 := by
  have he : (∑ i, κ r x i * F.H (fun y => Real.log (u y)) x i) =
      (∑ i, κ r x i * F.H u x i) / u x -
      ∑ i, κ r x i * (F.G u x i / u x)^2 := by
    rw [sum_div, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [(F.logD hu hp x i).2]
    ring
  unfold L
  rw [he,(F.logD hu hp x ⟨0,F.hn⟩).1]
  ring

theorem trace_h (x : X) :
    (∑ i, κ r x i * F.H h x i) = n - h x * T r x := by
  simp [F.radii,mul_sub,F.cancel,sum_sub_distrib,← sum_mul,T,mul_comm (h x)]

theorem Lh (x : X) : F.L h x =
    (1-(n:ℝ)) * V h σ f ϕ x + V h σ f ϕ x * h x * T r x - η x * h x := by
  rw [L, F.motion, F.trace_h]
  ring

theorem dt_r (x : X) (i : Fin n) : F.H (F.dt h) x i + F.dt h x =
    F.H (V h σ f ϕ) x i + V h σ f ϕ x - η x * r x i := by
  rw [F.motion, (F.subD F.sV (F.mul F.sη F.sh) x i).2.2, (F.mulD F.sη F.sh x i).2.2,
    (F.spatial x i).1, (F.spatial x i).2, F.radii]
  ring

theorem dt_det (x : X) : F.dt σ x =
    σ x * ((∑ i, κ r x i * F.H (V h σ f ϕ) x i) + V h σ f ϕ x * T r x - η x * n) := by
  rw [F.detTime]
  congr 1
  simp_rw [F.dt_r, mul_sub, mul_add, mul_left_comm (κ r x _) (η x), F.cancel, mul_one]
  rw [sum_sub_distrib, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← sum_mul, T]
  ring

theorem LV (x : X) : F.L (V h σ f ϕ) x =
    β ϕ (h x) * (V h σ f ϕ x)^2 + (V h σ f ϕ x)^2 * T r x -
    η x * (n + h x * β ϕ (h x)) * V h σ f ϕ x := by
  have e : F.dt (V h σ f ϕ) x =
      F.dt (θ h f ϕ) x * σ x + θ h f ϕ x * F.dt σ x :=
    (F.mulD F.sθ F.sσ x ⟨0,F.hn⟩).1
  rw [L,e,F.thetaTime,F.motion,F.dt_det]
  unfold V
  ring

theorem dt_R (x : X) : F.dt (F.R h) x = h x * V h σ f ϕ x -
    2 * η x * F.R h x + σ x * F.mixed h f ϕ x +
    θ h f ϕ x * ∑ i, F.G h x i * F.G σ x i := by
  rw [F.radiusTime,F.motion]
  have he : (∑ i, F.G h x i * F.G (fun z => V h σ f ϕ z - η z * h z) x i) =
      σ x * F.mixed h f ϕ x + θ h f ϕ x * (∑ i, F.G h x i * F.G σ x i) -
      η x * ∑ i, (F.G h x i)^2 := by
    simp only [Frame.mixed,mul_sum,← sum_add_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    have e : F.G (V h σ f ϕ) x i =
        F.G (θ h f ϕ) x i * σ x + θ h f ϕ x * F.G σ x i := (F.mulD F.sθ F.sσ x i).2.1
    rw [(F.subD F.sV (F.mul F.sη F.sh) x i).2.1, e, (F.mulD F.sη F.sh x i).2.1,
      (F.spatial x i).1]
    ring
  rw [he,Frame.R]
  ring

theorem trace_R (x : X) : σ x * (∑ i, κ r x i * F.H (F.R h) x i) =
    σ x * ((∑ i, r x i) - n * h x) + ∑ j, F.G h x j * F.G σ x j := by
  have he : σ x * (∑ i, κ r x i * ∑ j, F.G h x j * F.A x j i i) =
      ∑ j, F.G h x j * F.G σ x j := by
    simp only [F.detGrad,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    ring
  simp_rw [F.radiusHess,mul_add,← mul_assoc (κ r x _) (r x _), F.cancel,one_mul]
  rw [sum_add_distrib, mul_add, he, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]

theorem LR (x : X) : F.L (F.R h) x =
    (n+1 : ℝ) * h x * V h σ f ϕ x + σ x * F.mixed h f ϕ x -
    V h σ f ϕ x * (∑ i, r x i) - 2 * η x * F.R h x := by
  rw [L, F.dt_R]
  unfold V
  rw [mul_assoc (θ h f ϕ x) (σ x), F.trace_R]
  ring

theorem Qeq (x : X) : Q h σ f ϕ x = f x * ϕ (h x) * σ x := by
  have hp := F.ph x
  unfold Q V θ
  field_simp

theorem eq_3_7 (x : X) : F.L (Q h σ f ϕ) x =
    2 * V h σ f ϕ x / h x * F.Γ h (Q h σ f ϕ) x +
    (n + h x * β ϕ (h x) - 1) * Q h σ f ϕ x * (Q h σ f ϕ x - η x) := by
  have he := F.Lmul F.sh F.sQ x
  have hv : (fun y => h y * Q h σ f ϕ y) = V h σ f ϕ := by
    funext y
    exact mul_div_cancel₀ _ (F.ph y).ne'
  rw [hv,F.LV,F.Lh] at he
  have hp := F.ph x
  apply (mul_left_cancel₀ hp.ne')
  simp only [Q] at he ⊢
  field_simp at he ⊢
  linarith only [he]

end Flow

variable (F : Flow n h σ η r f ϕ)
include F

theorem lemma_3_1 (x : X) :
    F.L h x = (1-(n:ℝ)) * V h σ f ϕ x + V h σ f ϕ x * h x * T r x - η x * h x ∧
    F.L (F.R h) x = (n+1 : ℝ) * h x * V h σ f ϕ x + σ x * F.mixed h f ϕ x -
      V h σ f ϕ x * (∑ i, r x i) - 2 * η x * F.R h x ∧
    F.L (V h σ f ϕ) x = β ϕ (h x) * (V h σ f ϕ x)^2 + (V h σ f ϕ x)^2 * T r x -
      η x * (n + h x * β ϕ (h x)) * V h σ f ϕ x :=
  ⟨F.Lh x, F.LR x, F.LV x⟩

end Orlicz.Regularity
