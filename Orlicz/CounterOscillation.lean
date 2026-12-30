import Orlicz.CounterFlat
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # The limit angles of the solution selected in Section 5 -/

noncomputable section
open Set Filter Topology
namespace Orlicz.Counter

structure RadialSteps (T : ℝ) (x : ℕ → ℝ) : Prop where
  time : 0 < T
  pos : ∀ i, 0 < x i
  lower : ∀ i, -2*T*eta (x i) ≤ x (i+1) - x i
  upper : ∀ i, x (i+1) - x i ≤ -T*eta (x i)/2

namespace RadialSteps
variable {T : ℝ} {x : ℕ → ℝ} (s : RadialSteps T x)
include s

theorem anti : StrictAnti x := by
  apply strictAnti_nat_of_succ_lt
  intro i
  have hp := mul_pos s.time (eta_pos (x i))
  linarith [s.upper i]

theorem limit : Tendsto x atTop (𝓝[>] 0) := by
  have h := tendsto_atTop_ciInf s.anti.antitone
    ⟨0,by rintro _ ⟨i,rfl⟩; exact (s.pos i).le⟩
  let l := ⨅ i, x i
  have hl : 0 ≤ l := le_ciInf fun i => (s.pos i).le
  have e : l = 0 := by
    by_contra he
    have hc := (eta_deriv (lt_of_le_of_ne hl (Ne.symm he))).continuousAt
    have hh := le_of_tendsto_of_tendsto' ((h.comp (tendsto_add_atTop_nat 1)).sub h)
      ((tendsto_const_nhds.mul (hc.tendsto.comp h)).div_const 2) s.upper
    change l - l ≤ -T*eta l/2 at hh
    linarith [mul_pos s.time (eta_pos l)]
  exact tendsto_nhdsWithin_iff.mpr ⟨e ▸ (show Tendsto x atTop (𝓝 l) from h),
    Eventually.of_forall s.pos⟩

theorem ratio : Tendsto (fun i => x (i+1) / x i) atTop (𝓝 1) := by
  have hl : Tendsto (fun i => 1 - 2*T*err 1 (x i)) atTop (𝓝 1) := by
    simpa only [Function.comp_def,mul_zero,sub_zero] using
      (tendsto_const_nhds (x := (1:ℝ))).sub
        (((err_tendsto 1).comp s.limit).const_mul (2*T))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
  · intro i
    change 1 - 2*T*err 1 (x i) ≤ x (i+1) / x i
    rw [err, pow_one, le_div_iff₀ (s.pos i)]
    have hi := s.pos i
    have hx : (1 - 2*T*(eta (x i)*(x i)⁻¹))*x i = x i - 2*T*eta (x i) := by
      field_simp
    rw [hx]
    linarith [s.lower i]
  · intro i
    exact (div_le_one (s.pos i)).mpr (s.anti (Nat.lt_succ_self _)).le

theorem log_step : Tendsto (fun i => Real.log (x (i+1)) - Real.log (x i)) atTop (𝓝 0) := by
  have h := (Real.continuousAt_log (one_ne_zero : (1:ℝ) ≠ 0)).tendsto.comp s.ratio
  rw [Real.log_one] at h
  exact h.congr fun i => Real.log_div (s.pos _).ne' (s.pos _).ne'

/-- Stop immediately before crossing θ − 2πj. The overshoot tends to zero. -/
theorem oscillation (θ : ℝ) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧
      Tendsto (fun i => Real.sin (Real.log (x (k i)))) atTop (𝓝 (Real.sin θ)) := by
  let b (i : ℕ) := θ - (i : ℝ)*(2*Real.pi)
  have hb : Tendsto b atTop atBot := by
    have h := tendsto_neg_atTop_atBot.comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity : 0 < 2*Real.pi))
    simpa [Function.comp_def,sub_eq_add_neg,add_comm,b] using
      h.atBot_add (tendsto_const_nhds (x := θ))
  have hl : Tendsto (fun i => Real.log (x i)) atTop atBot :=
    Real.tendsto_log_nhdsGT_zero.comp s.limit
  have exists_cross (i : ℕ) : ∃ k, Real.log (x (k+1)) ≤ b i :=
    ((hl.comp (tendsto_add_atTop_nat 1)).eventually (eventually_le_atBot (b i))).exists
  let k := fun i => Nat.find (exists_cross i)
  have hk (i) : Real.log (x (k i+1)) ≤ b i := Nat.find_spec (exists_cross i)
  have ht : Tendsto k atTop atTop := by
    refine tendsto_atTop.mpr fun m => ?_
    filter_upwards [hb.eventually (eventually_lt_atBot (Real.log (x m)))] with i hi
    by_contra! h
    exact (not_lt.mpr (Real.log_le_log (s.pos m) (s.anti.antitone h))) ((hk i).trans_lt hi)
  have hh : ∀ᶠ i in atTop, b i < Real.log (x (k i)) := by
    filter_upwards [ht.eventually (eventually_gt_atTop 0)] with i hi
    have h := lt_of_not_ge (Nat.find_min (exists_cross i) (m := k i-1)
      (show k i-1 < k i by omega))
    rwa [Nat.sub_add_cancel hi] at h
  have he : Tendsto (fun i => b i - Real.log (x (k i))) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (s.log_step.comp ht) tendsto_const_nhds
    · exact Eventually.of_forall fun i => sub_le_sub (hk i) le_rfl
    · exact hh.mono fun i h => sub_nonpos.mpr h.le
  refine ⟨k,ht,?_⟩
  have he' : Tendsto (fun i => Real.log (x (k i)) - b i) atTop (𝓝 0) := by
    simpa only [neg_sub,neg_zero] using he.neg
  have hc := ((Real.continuous_sin.continuousAt.tendsto.comp he').mul (tendsto_const_nhds (x := Real.cos θ))).add
    ((Real.continuous_cos.continuousAt.tendsto.comp he').mul (tendsto_const_nhds (x := Real.sin θ)))
  rw [Real.sin_zero,Real.cos_zero,zero_mul,one_mul,zero_add] at hc
  apply hc.congr
  intro i
  simp only [Function.comp_apply]
  rw [← Real.cos_sub_nat_mul_two_pi θ i, ← Real.sin_sub_nat_mul_two_pi θ i]
  change Real.sin _ * Real.cos (b i) + Real.cos _ * Real.sin (b i) = _
  rw [← Real.sin_add,sub_add_cancel]

theorem angles {a : ℝ} (ha : 0 < a) {y : ℕ → ℝ}
    (hy : ∀ i, |y i - gamma a (x i)| ≤ ell (x i)) {θ : ℝ} (hθ : θ ∈ Icc (-a) a) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧ Tendsto (y ∘ k) atTop (𝓝 θ) := by
  have he : Tendsto (fun i => y i - gamma a (x i)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun i => by rw [Real.norm_eq_abs]; exact hy i) (ell_tendsto.comp s.limit)
  obtain ⟨k,hk,h⟩ := s.oscillation (Real.arcsin (θ/a))
  rw [Real.sin_arcsin ((le_div_iff₀ ha).mpr (by linarith [hθ.1]))
      ((div_le_iff₀ ha).mpr (by linarith [hθ.2]))] at h
  have hl := (he.comp hk).add (h.const_mul a)
  rw [zero_add,mul_div_cancel₀ _ ha.ne'] at hl
  exact ⟨k,hk,hl.congr fun i => sub_add_cancel _ _⟩

end RadialSteps
end Orlicz.Counter
