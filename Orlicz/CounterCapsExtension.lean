import Orlicz.CounterCapsRemainder
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

/-! # Smoothness of the circular average in half the squared radius

An even function of the radius is its value at zero plus the squared
radius times another smooth even function. Iteration gives an extension
of any prescribed finite order across the boundary. -/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace Orlicz.Counter

set_option maxHeartbeats 600000
set_option synthInstance.maxSize 1024

namespace Radial
variable {m : Domain → ℝ}

def quotient (m : Domain → ℝ) (q : Domain) :=
  ∫ s in (0:ℝ)..1, fderiv ℝ m (q.1,s*q.2) ((0:Param),1)

theorem quotient_smooth (hm : ContDiff ℝ ∞ m) : ContDiff ℝ ∞ (quotient m) := by
  let G := fun z : Domain × ℝ => fderiv ℝ m (z.1.1,z.2*z.1.2) ((0:Param),1)
  have hc : ContDiff ℝ ∞ G :=
    ((hm.fderiv_right (m := ∞) (by simp)).comp
      (contDiff_fst.fst.prodMk (contDiff_snd.mul contDiff_fst.snd))).clm_apply contDiff_const
  exact hc.parametric_intervalIntegral

theorem quotient_eq (hm : ContDiff ℝ ∞ m) (p : Param) (r : ℝ) :
    m (p,r) = m (p,0) + r * quotient m (p,r) := by
  let g := fun t => m (p,t*r)
  let d := fun t => r * fderiv ℝ m (p,t*r) ((0:Param),1)
  have hd (t) : HasDerivAt g (d t) t := by
    have ht := (hasDerivAt_const t p).prodMk ((hasDerivAt_id' t).mul_const r)
    have h := (hm.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t ht
    have he : ((0:Param),1*r) = r • ((0:Param),(1:ℝ)) := by ext <;> simp
    rw [he,map_smul,smul_eq_mul] at h
    exact h
  have hc : Continuous d := continuous_const.mul
    (((hm.fderiv_right (m := ∞) (by simp)).continuous.comp
      (continuous_const.prodMk (continuous_id.mul continuous_const))).clm_apply continuous_const)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (hc.intervalIntegrable (0:ℝ) 1)
  unfold quotient
  rw [← intervalIntegral.integral_const_mul]
  change m (p,r) = m (p,0) + ∫ s in (0:ℝ)..1, d s
  rw [he]
  simp [g]

def Even (m : Domain → ℝ) := ∀ p r, m (p,-r) = m (p,r)

theorem expansion (hm : ContDiff ℝ ∞ m) (he : Even m) :
    ∃ n : Domain → ℝ, ContDiff ℝ ∞ n ∧ Even n ∧
      ∀ p r, m (p,r) = m (p,0) + r^2*n (p,r) := by
  let k := quotient (quotient m)
  have hk : ContDiff ℝ ∞ k := quotient_smooth (quotient_smooth hm)
  refine ⟨fun q => (k q + k (q.1,-q.2))/2, (hk.add (hk.comp
    (contDiff_fst.prodMk contDiff_snd.neg))).div_const _,?_,?_⟩
  · intro p r
    simp [add_comm]
  · intro p r
    change m (p,r) = m (p,0)+r^2*((quotient (quotient m) (p,r) +
      quotient (quotient m) (p,-r))/2)
    have h₁ := quotient_eq hm p r
    have h₂ := quotient_eq hm p (-r)
    rw [quotient_eq (quotient_smooth hm) p r] at h₁
    rw [he p r, quotient_eq (quotient_smooth hm) p (-r)] at h₂
    linarith

theorem taylor (hm : ContDiff ℝ ∞ m) (he : Even m) (k : ℕ) :
    ∃ P N : Domain → ℝ, ContDiff ℝ ∞ P ∧ ContDiff ℝ ∞ N ∧
    ∀ q : Domain, 0 ≤ q.2 → m (coord q) = P q + rem k N q := by
  induction k generalizing m with
  | zero =>
    obtain ⟨n,hn,_,ha⟩ := expansion hm he
    refine ⟨fun q => m (q.1,0), fun q => 2 * n q,
      hm.comp (contDiff_fst.prodMk contDiff_const),contDiff_const.mul hn,fun q hq => ?_⟩
    simp only [coord,rem]
    rw [ha,Real.sq_sqrt (by positivity)]
    ring
  | succ k ih =>
    obtain ⟨n,hn,he',ha⟩ := expansion hm he
    obtain ⟨P,N,hP,hN,h⟩ := ih hn he'
    refine ⟨fun q => m (q.1,0)+2*q.2*P q,fun q => 2*N q,
      (hm.comp (contDiff_fst.prodMk contDiff_const)).add ((contDiff_const.mul contDiff_snd).mul hP),
      contDiff_const.mul hN,fun q hq => ?_⟩
    have hb := ha q.1 (Real.sqrt (2*q.2))
    rw [Real.sq_sqrt (by positivity)] at hb
    change m (coord q) = m (q.1,0)+2*q.2*n (coord q) at hb
    rw [hb,h q hq]
    unfold rem
    ring

theorem extension (hm : ContDiff ℝ ∞ m) (he : Even m) (k : ℕ) :
    ∃ g : Domain → ℝ, ContDiff ℝ k g ∧ ∀ q : Domain, 0 ≤ q.2 → g q = m (coord q) := by
  obtain ⟨P,N,hP,hN,h⟩ := taylor hm he k
  exact ⟨_,(hP.of_le (show (k : ℕ∞ω) ≤ ∞ by simp)).add (rem_smooth hN k),
    fun q hq => (h q hq).symm⟩

end Radial
end Orlicz.Counter
