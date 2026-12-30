import Orlicz.CounterVolEstimates

/-! # The angular expansion of the velocity -/

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Orlicz.Counter

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 650000

namespace Vol

variable {a b d x y z C : ℝ} {K : Phase → Pair} {F : ℝ → Pair} {B : ℝ × ℝ → Mat}

def velocity (B : ℝ × ℝ → Mat) (K : Phase → Pair) (F : ℝ → Pair) :=
  U B (moment K F)

theorem Plan.velocity_value (P : Plan a b K F B) (hx : x ∈ Ioo 0 b) (y : ℝ) :
    velocity B K F x y = -((B (x,y))⁻¹.mulVec
      ![partialX K F x y,partialY K F x y]) := by
  rw [velocity,U,(moment_x (j:=2) P.smooth P.cont hx.1 y).deriv,
    (moment_y (j:=2) P.smooth P.cont hx.1 y).deriv]

theorem Plan.on_graph (P : Plan a b K F B) (hx : x ∈ Ioo 0 b) :
    velocity B K F x (gamma a x) = -(eta x • ![1,deriv (gamma a) x]) := by
  rw [P.velocity_value hx,P.first_value hx,P.second_value hx]
  have he : ![eta x * coeff B a x 0, eta x * coeff B a x 1] =
      (B (graph a x)).mulVec (eta x • ![1,deriv (gamma a) x]) := by
    funext i
    fin_cases i <;> simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two,coeff] <;> ring
  rw [he]
  exact congrArg Neg.neg ((P.invert hx).identity _)

theorem Plan.component (P : Plan a b K F B) (hx : x ∈ Ioo 0 b) (y : ℝ) (i : Fin 2) :
    velocity B K F x y i =
      -((B (x,y))⁻¹ i 0 * partialX K F x y + (B (x,y))⁻¹ i 1 * partialY K F x y) := by
  rw [P.velocity_value hx]
  simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two]

private theorem matrix_remainder {X Y X' Y' A D A' D' m e : ℝ}
    (hC : 0 ≤ C) (_he : 0 ≤ e)
    (hA : |A| ≤ C) (hD : |D| ≤ C)
    (hdA : |A'-A| ≤ C*|z|) (hdD : |D'-D| ≤ C*|z|)
    (hx : |X' - X - m*z| ≤ 3*C*e*|z|) (hy : |Y'-Y| ≤ C*e*|z|)
    (hX : |X'| ≤ 8*C*e) (hY : |Y'| ≤ C*e) :
    |-(A'*X'+D'*Y') - -(A*X+D*Y) + A*m*z| ≤ 13*C^2*e*|z| := by
  have H : -(A'*X'+D'*Y') - -(A*X+D*Y) + A*m*z =
      -((A*(X'-X-m*z) + D*(Y'-Y)) + ((A'-A)*X'+(D'-D)*Y')) := by ring
  rw [H,abs_neg]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) (abs_add_le _ _)).trans ?_)
  simp only [abs_mul]
  have h1 := mul_le_mul hA hx (abs_nonneg _) hC
  have h2 := mul_le_mul hD hy (abs_nonneg _) hC
  have h3 := mul_le_mul hdA hX (abs_nonneg _) (mul_nonneg hC (abs_nonneg _))
  have h4 := mul_le_mul hdD hY (abs_nonneg _) (mul_nonneg hC (abs_nonneg _))
  linarith only [h1,h2,h3,h4]

namespace Estimates

variable (P : Estimates a b K F B C) (h : Tube a b x z)
include P h

theorem x_bound : |partialX K F x (gamma a x+z)| ≤ 8*C*err 2 x := by
  have h12 := err_le (m:=1) (n:=2) (by decide) h.mem.1 (h.mem.2.le.trans P.size)
  have h26 := err_le (m:=2) (n:=6) (by decide) h.mem.1 (h.mem.2.le.trans P.size)
  have he := (P.coeff_le h.mem 0).trans (mul_le_mul_of_nonneg_left h12 P.posC.le)
  rw [← P.first_value h.mem] at he
  have hm : |main B a x * z| ≤ 4*C*err 2 x := by
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_right (P.main_le h.mem) (abs_nonneg z)).trans ?_
    rw [mul_assoc (4*C)]
    exact mul_le_mul_of_nonneg_left h.size (by have := P.posC; positivity)
  have hh := P.x_change h
  have hv := (mul_le_mul_of_nonneg_right h26 (abs_nonneg z)).trans h.size
  have hc := mul_le_mul_of_nonneg_left hv P.posC.le
  exact abs_le.mpr (by constructor <;> linarith only
    [(abs_le.mp hh).1,(abs_le.mp hh).2,(abs_le.mp he).1,(abs_le.mp he).2,
      (abs_le.mp hm).1,(abs_le.mp hm).2,hc])

theorem y_bound : |partialY K F x (gamma a x+z)| ≤ C*err 2 x :=
  (P.moment_le _ h.mem _ (angle_in P.positive x h.angle)).1.trans
    (mul_le_mul_of_nonneg_left (err_le (by decide) h.mem.1
      (h.mem.2.le.trans P.size)) P.posC.le)

theorem remainder (i : Fin 2) :
    |velocity B K F x (gamma a x+z) i - velocity B K F x (gamma a x) i +
      (B (graph a x))⁻¹ i 0 * main B a x * z| ≤ 13*C^2*err 2 x*|z| := by
  rw [P.component h.mem _ i,P.component h.mem _ i]
  obtain ⟨h0,k0⟩ := P.inverse_le i 0 _ h.mem z h.angle
  obtain ⟨h1,k1⟩ := P.inverse_le i 1 _ h.mem z h.angle
  exact matrix_remainder P.posC.le (err_pos _ h.mem.1).le h0 h1 k0 k1
    (P.x_change h) (P.y_change h) (P.x_bound h) (P.y_bound h)

theorem change_bound (i : Fin 2) :
    |velocity B K F x (gamma a x+z) i - velocity B K F x (gamma a x) i| ≤
      17*C^2*err 6 x*|z| := by
  have h0 := (P.inverse_le i 0 _ h.mem z h.angle).1
  have he : |(B (graph a x))⁻¹ i 0 * main B a x * z| ≤ C*(4*C*err 6 x)*|z| := by
    rw [abs_mul,abs_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul h0 (P.main_le h.mem) (abs_nonneg _) P.posC.le) (abs_nonneg _)
  have hh := P.remainder h i
  have hl := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (err_le (m:=2) (n:=6) (by decide) h.mem.1 (h.mem.2.le.trans P.size))
    (sq_nonneg C)) (abs_nonneg z)
  exact abs_le.mpr (by constructor <;> linarith only
    [(abs_le.mp hh).1,(abs_le.mp hh).2,(abs_le.mp he).1,(abs_le.mp he).2,hl])

end Estimates
end Vol

end Orlicz.Counter
