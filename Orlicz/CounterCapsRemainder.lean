import Orlicz.CounterCapsKernel
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-! # A smoothness estimate for the remainder after taking the circular average -/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace Orlicz.Counter

set_option maxHeartbeats 600000
set_option synthInstance.maxSize 1024

namespace Radial

abbrev Domain := Param × ℝ

def coord (q : Domain) : Domain := (q.1, Real.sqrt (2*q.2))

theorem coord_cont : Continuous coord := by unfold coord; fun_prop

def rem (n : ℕ) (m : Domain → ℝ) (q : Domain) := q.2^(n+1)*m (coord q)

variable {m : Domain → ℝ} {q : Domain} {n : ℕ}

theorem derivative_zero (hm : ContDiff ℝ ∞ m) (hq : q.2 = 0) :
    HasFDerivAt (𝕜 := ℝ) (rem (n+1) m) 0 q := by
  have ht : HasFDerivAt (𝕜 := ℝ) (fun u : Domain => u.2^(n+1+1)) 0 q := by
    simpa [hq] using (hasFDerivAt_snd (𝕜 := ℝ) (p := q)).pow (n+1+1)
  have he := ht.isLittleO.norm_right.mul_isBigO
    ((hm.continuous.comp coord_cont).tendsto q |>.isBigO_one ℝ)
  rw [hasFDerivAt_iff_isLittleO]
  simpa [rem,hq,Function.comp_def] using he

theorem derivative_other (hm : ContDiff ℝ ∞ m) (hq : q.2 ≠ 0) :
    DifferentiableAt ℝ (rem (n+1) m) q ∧ ∀ v : Domain,
      fderiv ℝ (rem (n+1) m) q v =
      (n+1+1:ℝ) * q.2^(n+1) * v.2 * m (coord q) +
      q.2^(n+1+1) * fderiv ℝ m (coord q) (v.1, (Real.sqrt (2*q.2))⁻¹*v.2) := by
  have hs := (hasFDerivAt_snd (𝕜 := ℝ) (p := q))
  have hr := (hs.const_mul 2).sqrt (mul_ne_zero (by norm_num) hq)
  have hc := (hasFDerivAt_fst (𝕜 := ℝ) (p := q)).prodMk hr
  change HasFDerivAt coord _ q at hc
  have hd := (hs.pow (n+1+1)).mul (((hm.differentiable (by simp) _).hasFDerivAt).comp q hc)
  change HasFDerivAt (rem (n+1) m) _ q at hd
  refine ⟨hd.differentiableAt,fun v => ?_⟩
  rw [hd.fderiv]
  simp [nsmul_eq_mul]
  ring_nf

def firstTerm (n : ℕ) (m : Domain → ℝ) (v : Domain) (u : Domain) :=
  (n+1+1:ℝ) * v.2 * m u + u.2/2 * fderiv ℝ m u ((0:Param),v.2)

def secondTerm (m : Domain → ℝ) (v : Domain) (u : Domain) :=
  fderiv ℝ m u (v.1,(0:ℝ))

theorem derivative (hm : ContDiff ℝ ∞ m) (v : Domain) :
    (fun q => fderiv ℝ (rem (n+1) m) q v) =
      fun q => rem n (firstTerm n m v) q + q.2 * rem n (secondTerm m v) q := by
  funext q
  by_cases hq : q.2 = 0
  · rw [(derivative_zero (n:=n) hm hq).fderiv]
    simp [rem,hq]
  rw [(derivative_other hm hq).2 v]
  have ht : q.2 * (Real.sqrt (2*q.2))⁻¹ = (coord q).2 / 2 := by
    change _ = Real.sqrt (2*q.2)/2
    rcases le_or_gt q.2 0 with h|h
    · rw [Real.sqrt_eq_zero_of_nonpos (by linarith)]
      simp
    have hne : 0 < Real.sqrt (2*q.2) := by positivity
    field_simp
    rw [Real.sq_sqrt (by positivity)]
  have hv : (v.1, (Real.sqrt (2*q.2))⁻¹ * v.2) =
      (v.1,(0:ℝ)) + (Real.sqrt (2*q.2))⁻¹ • ((0:Param),v.2) := by
    ext <;> simp
  rw [hv,map_add,map_smul,smul_eq_mul]
  simp only [rem,firstTerm,secondTerm,← ht]
  ring

theorem rem_smooth (hm : ContDiff ℝ ∞ m) (k : ℕ) :
    ContDiff ℝ k (rem k m) := by
  induction k generalizing m with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact (continuous_snd.pow _).mul (hm.continuous.comp coord_cont)
  | succ k ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv_apply]
    refine ⟨fun q => ?_,by simp,fun v => ?_⟩
    · by_cases hq : q.2 = 0
      · exact (derivative_zero hm hq).differentiableAt
      · exact (derivative_other hm hq).1
    rw [derivative hm]
    have hh := hm.fderiv_right (m := ∞) (by simp)
    exact (ih (contDiff_const.mul hm |>.add
      ((contDiff_snd.div_const _).mul (hh.clm_apply contDiff_const)))).add
        (contDiff_snd.mul (ih (hh.clm_apply contDiff_const)))

end Radial
end Orlicz.Counter
