import Orlicz.RegularityFrame

/-! # Coefficients on a compact support interval

The bound on the radial function controls every component of the gradient of
h. In the Hessian of log Θ we separate the term β rᵢ. All remaining terms
involve derivatives of the prescribed data through order two and at most
first derivatives of h.
-/

noncomputable section
namespace Orlicz.Regularity
open Finset
variable {X : Type} {n : ℕ} {h σ η : X → ℝ} {r : X → Fin n → ℝ} {f : X → ℝ} {ϕ : ℝ → ℝ}
open Filter

namespace Uniform
variable {u v : X → ℝ}

theorem const (a : ℝ) : Uniform (fun _ : X => a) :=
  ⟨|a|+1,by positivity,fun _ => le_add_of_nonneg_right zero_le_one⟩

theorem add (hu : Uniform u) (hv : Uniform v) : Uniform (fun x => u x + v x) := by
  obtain ⟨A,hA,h₁⟩ := hu
  obtain ⟨B,hB,h₂⟩ := hv
  exact ⟨A+B,add_pos hA hB, fun x => (abs_add_le _ _).trans (add_le_add (h₁ x) (h₂ x))⟩

theorem neg (hu : Uniform u) : Uniform (fun x => -u x) := by
  obtain ⟨A,hA,h₁⟩ := hu
  exact ⟨A,hA,fun x => (abs_neg _).le.trans (h₁ x)⟩

theorem sub (hu : Uniform u) (hv : Uniform v) : Uniform (fun x => u x - v x) := by
  simpa only [sub_eq_add_neg] using hu.add hv.neg

theorem mul (hu : Uniform u) (hv : Uniform v) : Uniform (fun x => u x * v x) := by
  obtain ⟨A,hA,h₁⟩ := hu
  obtain ⟨B,hB,h₂⟩ := hv
  refine ⟨A*B,mul_pos hA hB,fun x => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (h₁ x) (h₂ x) (abs_nonneg _) hA.le

theorem div (hu : Uniform u) (hv : Uniform (fun x => (v x)⁻¹)) :
    Uniform (fun x => u x / v x) := by
  simpa only [div_eq_mul_inv] using hu.mul hv

theorem sq (hu : Uniform u) : Uniform (fun x => (u x)^2) := by
  simpa only [pow_two] using hu.mul hu

theorem sum {v : Fin n → X → ℝ} (hv : ∀ i, Uniform (v i)) :
    Uniform (fun x => ∑ i, v i x) := by
  choose M hM h using hv
  refine ⟨(∑ i, M i)+1,add_pos_of_nonneg_of_pos
    (sum_nonneg fun i _ => (hM i).le) zero_lt_one, fun x => ?_⟩
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i _ => h i x)).trans
    (le_add_of_nonneg_right zero_le_one))

theorem large (hu : Uniform u) : ∀ᶠ M : ℝ in atTop, ∀ x, |u x| ≤ M := by
  obtain ⟨A,_,h₁⟩ := hu
  exact (eventually_ge_atTop A).mono fun _ hM x => (h₁ x).trans hM

theorem large_all {v : Fin n → X → ℝ} (hv : ∀ i, Uniform (v i)) :
    ∀ᶠ M : ℝ in atTop, ∀ i x, |v i x| ≤ M := eventually_all.mpr fun i => (hv i).large

theorem on_range {a b : ℝ} (ha : 0 < a) (hh : ∀ x, h x ∈ Set.Icc a b)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Ioi 0)) : Uniform (fun x => g (h x)) := by
  obtain ⟨A,hA⟩ := isCompact_Icc.bddAbove_image
    (hg.abs.mono (show Set.Icc a b ⊆ Set.Ioi 0 from fun _ hy => ha.trans_le hy.1))
  refine ⟨max 1 A,zero_lt_one.trans_le (le_max_left _ _),fun x => ?_⟩
  exact (hA ⟨h x,hh x,rfl⟩).trans (le_max_right _ _)

end Uniform

namespace Flow

variable (F : Flow n h σ η r f ϕ)
include F

theorem grad_theta (x : X) (i : Fin n) : F.G (θ h f ϕ) x i =
    (F.G f x i * h x + f x * F.G h x i) * ϕ (h x) +
    f x * h x * (deriv ϕ (h x) * F.G h x i) := by
  have he := F.chain F.sh F.ph F.sϕ
  unfold θ
  rw [(F.mulD (F.mul F.sf F.sh) he.1 x i).2.1, (F.mulD F.sf F.sh x i).2.1, (he.2 x i).2.1]

def remainder (x : X) (i : Fin n) :=
  (F.H f x i * h x + 2 * F.G f x i * F.G h x i - f x * h x) * ϕ (h x) +
  2 * (F.G f x i * h x + f x * F.G h x i) * (deriv ϕ (h x) * F.G h x i) +
  f x * h x * (deriv (deriv ϕ) (h x) * (F.G h x i)^2 - deriv ϕ (h x) * h x)

theorem hess_theta (x : X) (i : Fin n) :
    F.H (θ h f ϕ) x i = θ h f ϕ x * β ϕ (h x) * r x i + F.remainder x i := by
  have he := F.chain F.sh F.ph F.sϕ
  unfold θ β remainder
  rw [(F.mulD (F.mul F.sf F.sh) he.1 x i).2.2, (F.mulD F.sf F.sh x i).2.2,
    (F.mulD F.sf F.sh x i).2.1, (he.2 x i).2.1, (he.2 x i).2.2, F.radii]
  have hp := F.ph x
  have hϕ := F.pϕ _ hp
  field_simp
  ring

theorem hess_log_theta (x : X) (i : Fin n) :
    F.H (fun y => Real.log (θ h f ϕ y)) x i =
    β ϕ (h x) * r x i +
      (F.remainder x i / θ h f ϕ x - (F.G (θ h f ϕ) x i / θ h f ϕ x)^2) := by
  rw [(F.logD F.sθ F.pθ x i).2,F.hess_theta]
  have hp := F.pθ x
  field_simp
  ring

variable {a b : ℝ}

theorem compact (ha : 0 < a) (hb : 0 < b)
    (hC : ∀ x, h x ∈ Set.Icc a b ∧ η x ∈ Set.Icc a b) :
    ∃ C, Coefficients F.toFrame h η r f ϕ C := by
  have hh (x) := (hC x).1
  have hR (x) : 2 * F.R h x ≤ b^2 := by
    obtain ⟨y,hy⟩ := F.radialSupport x
    exact hy.trans (pow_le_pow_left₀ (F.ph y).le (hh y).2 2)
  have gh (i) : Uniform (fun x => F.G h x i) := by
    refine ⟨b,hb,fun x => ?_⟩
    have hu := single_le_sum (f:=fun i => (F.G h x i)^2)
      (fun _ _ => sq_nonneg _) (mem_univ i)
    apply (sq_le_sq₀ (abs_nonneg _) hb.le).mp
    rw [sq_abs]
    have hr := hR x
    unfold Frame.R at hr
    linarith only [hr,hu,sq_nonneg (h x)]
  have uh : Uniform h := ⟨b,hb,fun x => by rw [abs_of_pos (F.ph x)]; exact (hh x).2⟩
  have ue : Uniform η := ⟨b,hb,fun x => by
    rw [abs_of_pos (ha.trans_le (hC x).2.1)]; exact (hC x).2.2⟩
  have ui : Uniform (fun x => (h x)⁻¹) :=
    Uniform.on_range ha hh (g:=fun t => t⁻¹) (continuousOn_id.inv₀ (fun _ hy => ne_of_gt hy))
  have p := Uniform.on_range ha hh F.sϕ.continuousOn
  have d := (contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi).mp F.sϕ |>.2
  have dp := Uniform.on_range ha hh d.continuousOn
  have ddp := Uniform.on_range ha hh
    ((contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi).mp d).2.continuousOn
  have pi := Uniform.on_range ha hh (F.sϕ.continuousOn.inv₀ (fun t ht => (F.pϕ t ht).ne'))
  have uβ : Uniform (fun x => β ϕ (h x)) :=
    ((Uniform.const 1).div ui).add (dp.div pi)
  obtain ⟨uf,ufi,df⟩ := F.bounded
  have up := uf.mul p
  have upi : Uniform (fun x => (f x * ϕ (h x))⁻¹) := by
    simpa only [mul_inv,Pi.inv_apply] using ufi.mul pi
  have ut : Uniform (θ h f ϕ) := (uf.mul uh).mul p
  have uti : Uniform (fun x => (θ h f ϕ x)⁻¹) := by
    simpa only [θ,mul_inv,Pi.inv_apply] using (ufi.mul ui).mul pi
  have gt (i) : Uniform (fun x => F.G (θ h f ϕ) x i) := by
    simp_rw [F.grad_theta]
    exact ((((df i).1.mul uh).add (uf.mul (gh i))).mul p).add
      ((uf.mul uh).mul (dp.mul (gh i)))
  have ur (i) : Uniform (fun x => F.remainder x i) := by
    have A := ((((df i).2.mul uh).add (((Uniform.const 2).mul (df i).1).mul (gh i))).sub
      (uf.mul uh)).mul p
    have B := ((Uniform.const 2).mul (((df i).1.mul uh).add (uf.mul (gh i)))).mul (dp.mul (gh i))
    have D := (uf.mul uh).mul ((ddp.mul (gh i).sq).sub (dp.mul uh))
    exact (A.add B).add D
  have hm : Uniform (F.mixed h f ϕ) :=
    Uniform.sum (v:=fun i x => F.G h x i * F.G (θ h f ϕ) x i) (fun i => (gh i).mul (gt i))
  have ua := (Uniform.const (n:ℝ)).add (uh.mul uβ)
  have ua' := ua.sub (Uniform.const 1)
  have uρ := (((Uniform.const ((n:ℝ)+1)).mul uh).mul ut).add hm
  have hl := Uniform.large_all
    (v:=fun i x => F.remainder x i / θ h f ϕ x - (F.G (θ h f ϕ) x i / θ h f ϕ x)^2)
    (fun i => ((ur i).div uti).sub ((gt i).div uti).sq)
  suffices ∀ᶠ C : ℝ in atTop, Coefficients F.toFrame h η r f ϕ C from this.exists
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (b^2),
    ut.large,uti.large,up.large,upi.large,(uβ.mul ut).large,(ue.mul ua).large,
    ua'.large,(ua'.neg.mul ue).large,uρ.large,uβ.large,hl]
    with C h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂
  have hc := zero_lt_one.trans_le h₀
  refine ⟨h₀, fun x => ?_,fun x => ?_, fun x => ?_,fun x => neg_le.mp (abs_le.mp (h₆ x)).1,
    fun x => (abs_le.mp (h₇ x)).2,fun x =>
    ⟨(abs_le.mp (h₈ x)).2,(abs_le.mp (h₉ x)).2⟩,fun x => (abs_le.mp (h₁₀ x)).2, fun x i => ?_⟩
  · linarith only [hR x,h₁,sq_nonneg b]
  · exact ⟨(inv_le_comm₀ hc (F.pθ x)).mpr (abs_le.mp (h₃ x)).2, (abs_le.mp (h₂ x)).2⟩
  · exact ⟨(inv_le_comm₀ hc (mul_pos (F.pf x) (F.pϕ _ (F.ph x)))).mpr
      (abs_le.mp (h₅ x)).2,(abs_le.mp (h₄ x)).2⟩
  · rw [F.hess_log_theta]
    linarith only [mul_le_mul_of_nonneg_right (abs_le.mp (h₁₁ x)).1 (F.pr x i).le,
      (abs_le.mp (h₁₂ i x)).1, Nat.cast_nonneg (α:=ℝ) n]

end Flow
end Orlicz.Regularity
