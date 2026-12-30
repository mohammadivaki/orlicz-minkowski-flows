import Orlicz.CounterCapsEquator
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # Coordinates in which the deficit is half the squared distance

The two tangent coordinates in the orthogonal projection chart are rescaled
separately. Their scale factors are nonzero at the origin. -/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace Orlicz.Counter

set_option maxHeartbeats 600000
set_option synthInstance.maxSize 1024

abbrev Plane := Ambient 1
abbrev Param := ℝ × ℝ

def across (y : ℝ) (u : Ambient 2) := -Real.sin y * u 0 + Real.cos y * u 1

def basisPoint (y c a b : ℝ) : Ambient 2 :=
  !₂[Real.cos y * c - Real.sin y * a, Real.sin y * c + Real.cos y * a, b]

def eqScale (p : Param) (u : Ambient 2) := 2*(R+p.1)/(1+⟪e p.2,u⟫)
def latScale (ε : ℝ) (p : Param) (u : Ambient 2) := eqScale p u - 2*ε*u 1

def front (ε : ℝ) (p : Param) (u : Ambient 2) : Plane :=
  !₂[Real.sqrt (eqScale p u) * across p.2 u, Real.sqrt (latScale ε p u) * u 2]

def back (ε : ℝ) (p : Param) (z : Plane) (u : Ambient 2) : Ambient 2 :=
  let a := z 0 / Real.sqrt (eqScale p u)
  let b := z 1 / Real.sqrt (latScale ε p u)
  basisPoint p.2 (Real.sqrt (1-a^2-b^2)) a b

def equation (ε : ℝ) (q : (Param × Plane) × Ambient 2) :=
  q.2 - back ε q.1.1 q.1.2 q.2

theorem e_smooth : ContDiff ℝ ω e := by
  apply (contDiff_piLp 2).mpr
  intro i
  fin_cases i <;> simp [e] <;> fun_prop

theorem basisPoint_along (y c a b : ℝ) : ⟪e y,basisPoint y c a b⟫ = c := by
  simp [e_inner,basisPoint]
  linear_combination c * Real.sin_sq_add_cos_sq y

theorem basisPoint_across (y c a b : ℝ) : across y (basisPoint y c a b) = a := by
  simp [across,basisPoint]
  linear_combination a * Real.sin_sq_add_cos_sq y

theorem basisPoint_norm (y c a b : ℝ) :
    ‖basisPoint y c a b‖ ^ 2 = c^2+a^2+b^2 := by
  rw [← real_inner_self_eq_norm_sq,coordinates]
  simp [basisPoint]
  linear_combination (c^2+a^2) * Real.sin_sq_add_cos_sq y

theorem basisPoint_expand (y : ℝ) (u : Ambient 2) :
    basisPoint y ⟪e y,u⟫ (across y u) (u 2) = u := by
  ext i
  fin_cases i <;> simp [basisPoint,e_inner,across]
  · linear_combination u 0 * Real.sin_sq_add_cos_sq y
  · linear_combination u 1 * Real.sin_sq_add_cos_sq y

theorem plane_norm (z : Plane) : ‖z‖^2 = z 0^2+z 1^2 := by
  rw [← real_inner_self_eq_norm_sq]
  rw [PiLp.inner_apply]
  simp [Fin.sum_univ_two,sq]

theorem back_zero (ε : ℝ) (p : Param) (u : Ambient 2) :
    back ε p 0 u = e p.2 := by
  simp [back,basisPoint,e]

theorem eqScale_e (p : Param) : eqScale p (e p.2) = R+p.1 := by
  rw [eqScale,real_inner_self_eq_norm_sq,norm_e]
  ring

theorem latScale_e (ε : ℝ) (p : Param) :
    latScale ε p (e p.2) = R+p.1-2*ε*Real.sin p.2 := by
  rw [latScale,eqScale_e]
  simp [e]

theorem front_e (ε : ℝ) (p : Param) : front ε p (e p.2) = 0 := by
  ext i
  fin_cases i <;> simp [front,across,e,mul_comm]

def center : (Param × Plane) × Ambient 2 := (0,e 0)

theorem equation_center (ε : ℝ) : equation ε center = 0 := by
  simp [equation,center,back_zero]

theorem scales_smooth (ε : ℝ) :
    ContDiffAt ℝ ω (fun q : Param × Ambient 2 => Real.sqrt (eqScale q.1 q.2))
      (0, e 0) ∧
    ContDiffAt ℝ ω (fun q : Param × Ambient 2 => Real.sqrt (latScale ε q.1 q.2))
      (0, e 0) := by
  have hc : ContDiffAt ℝ ω (fun q : Param × Ambient 2 => eqScale q.1 q.2)
      (0,e 0) := by
    unfold eqScale
    refine ContDiffAt.div (by fun_prop) (contDiffAt_const.add (ContDiffAt.inner ℝ ?_ contDiffAt_snd)) ?_
    · exact e_smooth.contDiffAt.comp _ (contDiffAt_snd.comp _ contDiffAt_fst)
    · norm_num [real_inner_self_eq_norm_sq,norm_e]
  have ha : eqScale 0 (e 0) = R := by simpa using eqScale_e 0
  have hb : latScale ε 0 (e 0) = R := by simpa using latScale_e ε 0
  refine ⟨hc.sqrt (by norm_num [ha,R]), ?_⟩
  apply ContDiffAt.sqrt
  · unfold latScale
    exact hc.sub (by fun_prop)
  · norm_num [hb,R]

theorem equation_smooth (ε : ℝ) : ContDiffAt ℝ ω (equation ε) center := by
  let c : ((Param × Plane) × Ambient 2) → Param × Ambient 2 := fun q => (q.1.1,q.2)
  have hc : ContDiffAt ℝ ω c center := by unfold c; fun_prop
  have ha := ((scales_smooth ε).1.comp center hc)
  have hb := ((scales_smooth ε).2.comp center hc)
  have h₀ : eqScale 0 (e 0) = R := by simpa using eqScale_e 0
  have h₁ : latScale ε 0 (e 0) = R := by simpa using latScale_e ε 0
  let a := fun q : (Param × Plane) × Ambient 2 => q.1.2 0 / Real.sqrt (eqScale q.1.1 q.2)
  let b := fun q : (Param × Plane) × Ambient 2 => q.1.2 1 / Real.sqrt (latScale ε q.1.1 q.2)
  have hA : ContDiffAt ℝ ω a center :=
    ContDiffAt.div (by fun_prop) ha (by norm_num [center,h₀,R,c])
  have hB : ContDiffAt ℝ ω b center :=
    ContDiffAt.div (by fun_prop) hb (by norm_num [center,h₁,R,c])
  have hC : ContDiffAt ℝ ω (fun q => Real.sqrt (1-a q^2-b q^2)) center :=
    ((contDiffAt_const.sub (hA.pow 2)).sub (hB.pow 2)).sqrt (by simp [a,b,center])
  unfold equation
  refine ContDiffAt.sub contDiffAt_snd ?_
  apply (contDiffAt_piLp 2).mpr
  intro i
  change ContDiffAt ℝ ω (fun q => basisPoint q.1.1.2
    (Real.sqrt (1-a q^2-b q^2)) (a q) (b q) i) center
  fin_cases i <;> simp [basisPoint] <;> fun_prop

end Orlicz.Counter
