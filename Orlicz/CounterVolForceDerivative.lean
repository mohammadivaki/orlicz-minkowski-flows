import Orlicz.CounterTimeScalar
import Orlicz.CounterTimeEnergy

/-! # Differentiating the potential in translation coordinates -/

noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff NNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical ChristoffelMinkowski.Short
open TauCeti TauCeti.ParabolicSpaceTime
open ParabolicCurvature ParabolicCurvature.Analysis ParabolicCurvature.Evolution

namespace Orlicz.Counter

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000

attribute [local instance] derivativesGroup derivativesSpace bilinearGroup bilinearSpace
  dualGroup dualSpace derivativesFinite

namespace Time

variable {α : ℝ≥0} {T ε : ℝ} {p : ℝ × ℝ} {b : Space 2 α} {w : Ambient 2 → ℝ}

variable {F : ℝ → Pair} {s d x y : ℝ}

namespace Force


theorem integral_deriv {S : Type} [MetricSpace S] [MeasurableSpace S]
    [BorelSpace S] [CompactSpace S] {μ : Measure S} [IsFiniteMeasure μ]
    {A B : ℝ → S → ℝ} (hA : ∀ t, Continuous (A t)) (hB : Continuous B.uncurry)
    (hd : ∀ t u, HasDerivAt (fun r => A r u) (B t u) t) (z : ℝ) :
    HasDerivAt (fun t => ∫ u, A t u ∂μ) (∫ u, B z u ∂μ) z := by
  let a (t) : C(S,ℝ) := ⟨A t,hA t⟩
  let b (t) : C(S,ℝ) := ⟨B t,hB.comp (continuous_const.prodMk continuous_id)⟩
  have hc : Continuous b := ContinuousMap.continuous_of_continuous_uncurry b hB
  have hh := derivative_of_pointwise convex_univ a b (hc.comp continuous_subtypeVal)
    (fun t _ u => (hd t u).hasDerivWithinAt) z trivial
  exact (integrate μ).hasFDerivAt.comp_hasDerivAt z (hasDerivWithinAt_univ.mp hh)

theorem differentiate (hF : Perturbation F) (z : ℝ) (ε : ℝ)
    {h k : ℝ → Directions 2 → ℝ} (hh : Continuous h.uncurry) (hk : Continuous k.uncurry)
    (hd : ∀ t u, HasDerivAt (fun r => h r u) (k t u) t) :
    HasDerivAt (fun t => ∫ u, g ε u * J F (h t u) ∂area 2)
      (∫ u, g ε u * k z u * deriv (J F) (h z u) ∂area 2) z := by
  have hc : Continuous (fun q : ℝ × Directions 2 =>
      g ε q.2 * k q.1 q.2 * deriv (J F) (h q.1 q.2)) :=
    (((g ε).continuous.comp continuous_snd).mul hk).mul
      ((contDiff_infty_iff_deriv.mp (J_smooth hF.smooth)).2.continuous.comp hh)
  refine integral_deriv (B:=fun t u => g ε u * k t u * deriv (J F) (h t u))
    (fun t => (g ε).continuous.mul ((J_smooth hF.smooth).continuous.comp
      (hh.comp (continuous_const.prodMk continuous_id)))) hc ?_ z
  intro t u
  have hu := ((J_smooth hF.smooth).differentiable (by simp) (h t u)).hasDerivAt
  apply ((hu.comp t (hd t u)).const_mul (g ε u)).congr_deriv
  ring

def grad (ε : ℝ) (F : ℝ → Pair) (p : ℝ × ℝ) (i : Fin 2) :=
  ∫ u, g ε u * ⟪basis p i,u.val⟫ * deriv (J F) (Hp ε p.1 p.2 u) ∂area 2

theorem grad_x (hF : Perturbation F) (ε x y : ℝ) :
    deriv (fun z => W ε F z y) x = grad ε F (x,y) 0 := by
  apply HasDerivAt.deriv
  apply differentiate hF x ε (h:=fun t u => Hp ε t y u) (k:=fun t u => ⟪basis (t,y) 0,u.val⟫)
  · simp only [Hp,ContinuousMap.coe_mk]
    fun_prop
  · simp only [basis_zero]
    fun_prop
  exact fun t u => Hp_deriv_x ε t y u

theorem grad_y (hF : Perturbation F) (ε x y : ℝ) :
    deriv (W ε F x) y = grad ε F (x,y) 1 := by
  apply HasDerivAt.deriv
  apply differentiate hF y ε (h:=fun t u => Hp ε x t u) (k:=fun t u => ⟪basis (x,t) 1,u.val⟫)
  · simp only [Hp,ContinuousMap.coe_mk,real_inner_smul_left,e_inner]
    fun_prop
  · simp only [basis_inner_one]
    fun_prop
  exact fun t u => Hp_deriv_y ε x t u

theorem velocity (hF : Perturbation F) (ε : ℝ) (p : ℝ × ℝ) (i : Fin 2) :
    U (Gram ε) (Counter.W ε F) p.1 p.2 i = - ((Gram ε p)⁻¹ i 0 * grad ε F p 0 +
      (Gram ε p)⁻¹ i 1 * grad ε F p 1) := by
  simp [U,grad_x hF,grad_y hF,Matrix.mulVec,dotProduct,Fin.sum_univ_two]

end Force
end Time

end Orlicz.Counter
