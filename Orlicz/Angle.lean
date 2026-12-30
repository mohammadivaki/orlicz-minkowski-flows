import Orlicz.Convergence

noncomputable section
open Set Filter Topology MeasureTheory
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace Orlicz.Path
variable {n : ℕ} {f : Profile n} {ϕ : ℝ → ℝ} {μ : Measure (Directions n)} {X : Path n}

/-- The first variation of volume minus the Orlicz functional, relative to spherical area. -/
def grad (f : Profile n) (ϕ : ℝ → ℝ) (M : Surface n) (u : Directions n) :=
  M.σ u - 1 / (f u * ϕ (M.h u))

def norm2 (g : Directions n → ℝ) := Real.sqrt (∫ u, g u ^ 2 ∂area n)

theorem norm2_sq (g : Directions n → ℝ) :
    norm2 g ^ 2 = ∫ u, g u ^ 2 ∂area n :=
  Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))

theorem pairing_bound (ψ : Profile n) (g : Directions n → ℝ) (hg : Continuous g) :
    |∫ u, ψ u * g u ∂area n| ≤ norm2 ψ * norm2 g := by
  calc
    _ ≤ ∫ u, ‖ψ u‖ * ‖g u‖ ∂area n := by
      simpa only [norm_mul, Real.norm_eq_abs] using
        norm_integral_le_integral_norm (μ := area n) (f := fun u => ψ u * g u)
    _ ≤ _ := by
      simpa only [norm2, Real.sqrt_eq_rpow, Real.rpow_two, Real.norm_eq_abs, sq_abs] using
        integral_mul_norm_le_Lp_mul_Lq (μ := area n) Real.HolderConjugate.two_two
          (ψ.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (hg.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

theorem grad_cont (d : Datum f μ) (P : Speed ϕ) (M : Surface n) :
    Continuous (grad f ϕ M) :=
  M.σ.continuous.sub (continuous_const.div (f.continuous.mul (P.comp M))
    (fun u => (mul_pos (d.pos u) (P.pos _ (M.pos u))).ne'))

theorem velocity_grad (d : Datum f μ) (P : Speed ϕ) (N : X.Local) {t : ℝ} (ht : t ∈ X.D)
    (u : Directions n) :
    X.v f ϕ t u = f u * X.h t u * ϕ (X.h t u) * grad f ϕ (X.M t) u := by
  have hf := d.pos u
  have hp := P.pos _ ((X.M t).pos u)
  unfold v velocity h grad
  rw [N t ht]
  field_simp

private theorem weight_control (d : Datum f μ) (P : Speed ϕ) (B : X.Controlled) :
    ∃ c : ℝ, 0 < c ∧ ∀ t ∈ X.D, ∀ u,
      c ≤ f u * X.h t u * ϕ (X.h t u) ∧ c ≤ 1 / (f u * X.h t u * ϕ (X.h t u)) := by
  obtain ⟨a, b, ha, _, hb⟩ := B
  let K := (univ : Set (Directions n)) ×ˢ Icc a b
  let W := fun x : Directions n × ℝ => f x.1 * x.2 * ϕ x.2
  have hk : IsCompact K := isCompact_univ.prod isCompact_Icc
  have hp : ∀ x ∈ K, 0 < W x := by
    intro x hx
    have h := ha.trans_le hx.2.1
    exact mul_pos (mul_pos (d.pos _) h) (P.pos _ h)
  have hc : ContinuousOn W K :=
    ((f.continuous.comp continuous_fst).mul continuous_snd).continuousOn.mul
      (P.smooth.continuousOn.comp continuous_snd.continuousOn (fun x hx => ha.trans_le hx.2.1))
  have hi : ContinuousOn (fun x => 1 / W x) K :=
    continuousOn_const.div hc (fun x hx => (hp x hx).ne')
  obtain ⟨c, hc₀, h⟩ := hk.exists_forall_le' (hc.inf hi) (a := 0)
    (fun x hx => lt_min (hp x hx) (one_div_pos.mpr (hp x hx)))
  exact ⟨c, hc₀, fun t ht u => le_min_iff.mp
    (h (u, X.h t u) ⟨mem_univ _, (hb (⟨t, ht⟩, u)).1⟩)⟩

/-- The two bounds follow from the same weighted square in the dissipation. -/
theorem norm_control [IsFiniteMeasure μ] (d : Datum f μ) (P : Speed ϕ)
    (B : X.Controlled) (N : X.Local) :
    ∃ c : ℝ, 0 < c ∧ ∀ t ∈ X.D,
      c * norm2 (grad f ϕ (X.M t)) ^ 2 ≤ X.J μ f ϕ t ∧
      c * norm2 (X.v f ϕ t) ^ 2 ≤ X.J μ f ϕ t := by
  obtain ⟨c, hc, h⟩ := weight_control d P B
  refine ⟨c, hc, ?_⟩
  intro t ht
  let W := fun u => f u * X.h t u * ϕ (X.h t u)
  have hw (u) : 0 < W u := hc.trans_le (h t ht u).1
  have cw : Continuous W := (f.continuous.mul (X.h t).continuous).mul (P.comp (X.M t))
  have cv : Continuous (X.v f ϕ t) := P.vcont _ _
  have cj : Integrable (fun u => (1 / W u) * X.v f ϕ t u ^ 2) (area n) :=
    cint ((continuous_const.div cw (fun u => (hw u).ne')).mul (cv.pow 2))
  have hj : X.J μ f ϕ t = ∫ u, (1 / W u) * X.v f ϕ t u ^ 2 ∂area n := by
    unfold J dissipation
    rw [d.integrate]
    apply integral_congr_ae
    refine ae_of_all _ fun u => ?_
    dsimp only [W, Path.h]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  rw [hj, norm2_sq, norm2_sq, ← integral_const_mul, ← integral_const_mul]
  constructor
  · apply integral_mono (cint (continuous_const.mul ((grad_cont d P _).pow 2))) cj
    intro u
    calc
      _ ≤ W u * grad f ϕ (X.M t) u ^ 2 := mul_le_mul_of_nonneg_right (h t ht u).1 (sq_nonneg _)
      _ = (1 / W u) * X.v f ϕ t u ^ 2 := by
        have hv : X.v f ϕ t u = W u * grad f ϕ (X.M t) u := velocity_grad d P N ht u
        rw [hv]
        have := hw u
        field_simp
  · apply integral_mono (cint (continuous_const.mul (cv.pow 2))) cj
    exact fun u => mul_le_mul_of_nonneg_right (h t ht u).2 (sq_nonneg _)

/-- The angle inequality for the local flow. -/
theorem angle [IsFiniteMeasure μ] (d : Datum f μ) (P : Speed ϕ) (B : X.Controlled)
    (N : X.Local) : ∃ c : ℝ, 0 < c ∧ ∀ t ∈ X.D,
    c * norm2 (grad f ϕ (X.M t)) * norm2 (X.v f ϕ t) ≤ X.J μ f ϕ t := by
  obtain ⟨c, hc, h⟩ := norm_control d P B N
  refine ⟨c, hc, ?_⟩
  intro t ht
  obtain ⟨hg, hv⟩ := h t ht
  nlinarith only [hg, hv, mul_nonneg hc.le
    (sq_nonneg (norm2 (grad f ϕ (X.M t)) - norm2 (X.v f ϕ t)))]

end Orlicz.Path
