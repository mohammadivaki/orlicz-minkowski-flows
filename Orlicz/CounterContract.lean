import Orlicz.CounterDecay
import Orlicz.CounterTimeUnique

/-! # Stable contraction after a fixed time -/

noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff NNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical ChristoffelMinkowski.Short
open TauCeti TauCeti.ParabolicSpaceTime
open ParabolicCurvature.Analysis


namespace Orlicz.Counter.Time

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 750000

attribute [local instance] derivativesGroup derivativesSpace bilinearGroup bilinearSpace
  dualGroup dualSpace derivativesFinite

open ParabolicCurvature ParabolicCurvature.Evolution

namespace Spectrum

variable {α : ℝ≥0} {D : Ambient 2 → Rate 2} {T : ℝ}
  {W : Solver 2 α T} {B : Rates 2 α T} {a : Jets 2 α T} {u : ℝ → Ambient 2 → ℝ}

variable {G : Point 2 → ℝ}

def shift {s : ℝ} (hs : 0 ≤ s) (ht : s+1 ≤ T) : Clock 1 T where
  act t := t+s
  on_slab _ h := ⟨add_nonneg h.1 hs,by linarith [h.2]⟩
  nonexp r t := by simp

theorem solves.shifted (h : solves D a u) {s : ℝ} (hs : 0 ≤ s) (ht : s+1 ≤ T) :
    solves D ((shift hs ht).pull a) (fun t => u (t+s)) := by
  intro t
  let c := shift hs ht
  refine ⟨(h (c.eval t)).1,fun x => ?_⟩
  have hh : HasDerivWithinAt (fun z => z+s) 1 (Icc 0 1) t :=
    ((hasDerivAt_id' (t:ℝ)).add_const s).hasDerivWithinAt
  have hd := HasDerivWithinAt.comp (h:=fun z => z+s) (h₂:=fun z => u z x.val)
    (t:ℝ) ((h (c.eval t)).2 x) hh c.on_slab
  rw [mul_one] at hd
  exact hd

theorem exp_bound {i : ℕ} {s : ℝ} (hs : i ≤ s) :
    (2:ℝ)^(2*i) ≤ Real.exp (4*s) := by
  have he : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  apply (pow_le_pow_left₀ (by norm_num) he (2*i)).trans
  rw [← Real.exp_natCast_mul,Real.exp_le_exp]
  push_cast
  linarith

theorem scale_energy {d K r E : ℝ} {i : ℕ} {s : ℝ} (hd : 0 < d)
    (hk : initialConstant < d*K^2) (hr : 0 < r) (hs : i ≤ s)
    (he : Real.exp (4*s) * E ≤ initialConstant * r^2) :
    E < d*(K*r/(2:ℝ)^i)^2 := by
  refine lt_of_mul_lt_mul_left ?_ (Real.exp_pos (4*s)).le
  apply (he.trans_lt (mul_lt_mul_of_pos_right hk (sq_pos_of_pos hr))).trans_le
  apply le_trans _ (mul_le_mul_of_nonneg_right (exp_bound hs) (by positivity))
  rw [mul_comm 2 i,pow_mul]
  field_simp
  exact le_rfl

theorem contract_time (hα : 0 < α) (hα₁ : α < 1)
    (A : Scalar.Operator (f 0) (fun _ => 1) G)
    (he : Elliptic (Ref G)) {W₁ : Solver 2 α 1} {B₁ : Rates 2 α 1}
    (hW₁ : LinearSolves (Ref G) W₁) (hB₁ : Acts (Ref G) B₁)
    {c : ℝ} (hc : 0 < c) :
    ∃ T : ℝ, 1 < T ∧ 4 ≤ Real.exp (2*T) ∧ ∀ (a : Jets 2 α T) (u : ℝ → Ambient 2 → ℝ),
      solves (Ref G) a u → Stable (fun x => u 0 x.val) →
      ∀ (hT : 0 < T), ‖trace (t₁ hT) a‖ ≤ c*‖trace (t₀ hT) a‖ := by
  have hd : SmoothRate (Ref G) := rate_smooth small_zero x_zero A 0
  obtain ⟨d,hp,hs⟩ := smoothing hα hα₁ hd he hW₁ hB₁
  obtain ⟨K,hK⟩ := exists_gt (max (1:ℝ) (initialConstant/d))
  have hk := (max_lt_iff.mp hK).1
  have hK' : initialConstant < d*K^2 := by
    have hh := (div_lt_iff₀ hp).mp (max_lt_iff.mp hK).2
    exact hh.trans_le (by nlinarith [mul_le_mul_of_nonneg_left (show K ≤ K^2 by nlinarith) hp.le])
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (K/c) (by norm_num : (1:ℝ) < 2)
  let T : ℝ := ((N+2 : ℕ) : ℝ)
  have ht : 2 ≤ T := by unfold T; push_cast; linarith
  refine ⟨T,by linarith,by linarith [Real.add_one_le_exp (2*T)],?_⟩
  intro a u h h₀ hT
  let b := trace (t₀ hT) a
  let I (i : ℕ) (hi : (i:ℝ) ≤ T) : Icc (0:ℝ) T := ⟨i,by positivity,hi⟩
  have hb : Represents b (u 0) := (h (t₀ hT)).1
  have ha (r : ℝ) (hr : ‖b‖ < r) : ‖trace (t₁ hT) a‖ ≤ c*r := by
    have hr' := (norm_nonneg _).trans_lt hr
    have hier (i : ℕ) (hi : (i:ℝ) ≤ T) : ‖trace (I i hi) a‖ ≤ K*r/2^i := by
      induction i with
      | zero =>
        rw [pow_zero,div_one]
        have e : I 0 hi = t₀ hT := Subtype.ext (Nat.cast_zero)
        rw [e]
        exact hr.le.trans (le_mul_of_one_le_left hr'.le hk.le)
      | succ i ih =>
        have hi' : (i:ℝ)+1 ≤ T := by simpa using hi
        have hpre : (i:ℝ) ≤ T := by linarith
        have hq := h.shifted (Nat.cast_nonneg i) hi'
        have hh : ‖trace (t₀ zero_lt_one) ((shift (Nat.cast_nonneg i) hi').pull a)‖ ≤
            K*r/2^i := by
          have ht' : (shift (Nat.cast_nonneg i) hi').eval (t₀ zero_lt_one) = I i hpre :=
            Subtype.ext (zero_add _)
          change ‖trace ((shift (Nat.cast_nonneg i) hi').eval (t₀ zero_lt_one)) a‖ ≤ _
          rw [ht']
          exact ih hpre
        have hK0 : 0 < K := by linarith
        have hh' := hs hq _ (by positivity) hh (fun t => by
          let z := (shift (Nat.cast_nonneg i) hi').eval t
          apply scale_energy hp hK' hr' (show (i:ℝ) ≤ z.val from le_add_of_nonneg_left t.prop.1)
          have hin : 0 ≤ initialConstant := by unfold initialConstant; positivity
          exact (energy_decay hT A h h₀ z).trans ((initialBound hb).trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hr.le _) hin)))
        have h₁ : (shift (Nat.cast_nonneg i) hi').eval (t₁ zero_lt_one) = I (i+1) hi :=
          Subtype.ext (show 1+(i:ℝ) = ((i+1:ℕ):ℝ) by push_cast; ring)
        rw [← h₁,pow_succ]
        exact hh'.trans_eq (by ring)
    have hlast : I (N+2) le_rfl = t₁ hT := rfl
    rw [← hlast]
    apply (hier (N+2) le_rfl).trans
    have hh := (div_lt_iff₀ hc).mp hN
    rw [div_le_iff₀ (by positivity : 0 < (2:ℝ)^(N+2))]
    have hlt : K ≤ 2^(N+2)*c := hh.le.trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) hc.le)
    linarith [mul_le_mul_of_nonneg_right hlt hr'.le]
  apply le_of_forall_gt_imp_ge_of_dense
  intro s h'
  have hr : ‖b‖ < s/c := (lt_div_iff₀ hc).mpr (by rwa [mul_comm])
  exact (ha _ hr).trans_eq (mul_div_cancel₀ _ hc.ne')

end Spectrum
end Orlicz.Counter.Time
