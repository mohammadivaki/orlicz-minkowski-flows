import Orlicz.CounterCapsSurface

/-! # The two values of the area density on the equator -/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace Orlicz.Counter

set_option maxHeartbeats 600000
set_option synthInstance.maxSize 1024

private theorem cubic_D (u v : Ambient 2) :
    fderiv ℝ cubic u v = v 1 * (u 2)^2 + u 1 * (2 * u 2 * v 2) := by
  have h₁ := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 u 1
  have h₂ := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 u 2
  change fderiv ℝ ((fun u : Ambient 2 => u 1) * (fun u => u 2 ^ 2)) u v = _
  rw [(h₁.mul (h₂.pow 2)).fderiv]
  simp
  ring

theorem form_cubic (u v w : Ambient 2) :
    Newton.form cubic u v w =
      v 1 * (2*u 2*w 2) + w 1 * (2*u 2*v 2) + u 1 * (2*w 2*v 2) -
        2*cubic u * ⟪v,w⟫ := by
  have hd := ((cubic_smooth.fderiv_right (m := ∞) (by simp)).differentiable
    (by simp) u).hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) v u)
  have he : (fun x => fderiv ℝ cubic x v) =
      fun x => v 1 * (x 2)^2 + x 1*(2*x 2*v 2) := funext (fun x => cubic_D x v)
  have h₁ := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 u 1
  have h₂ := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 u 2
  rw [he] at hd
  have hx := hd.unique (((h₂.pow 2).const_mul (v 1)).add (h₁.mul
    ((h₂.const_mul 2).mul_const (v 2))))
  have hy := congrArg (fun L : Ambient 2 →L[ℝ] ℝ => L w) hx
  simp at hy
  rw [Newton.form,cubic_D,hy,cubic]
  ring

theorem form_Hext (ε : ℝ) (u : Directions 2) (v w : Ambient 2) :
    Newton.form (Hext ε) u.val v w =
      ⟪v,w⟫ + ε * Newton.form cubic u.val v w := by
  rw [show Hext ε = fun w => (fun _ : Ambient 2 => (1:ℝ)) w + ε*cubic w from rfl,
    Newton.form_affine Newton.smooth_one (fun _ => cubic_smooth.contDiffAt)]
  simp [Newton.form]

theorem g_equator (ε : ℝ) (u : Directions 2) (hu : u.val 2 = 0) :
    g ε u = 1 + 2 * ε * u.val 1 := by
  obtain ⟨a,ha,_⟩ := Newton.principal_form Newton.smooth_one (principal_constant u zero_lt_one)
  have hx := congrArg (fun v : Ambient 2 => v 2)
    (ha.expansion (!₂[0,0,1] : Ambient 2))
  simp [Newton.project, coordinates, Fin.sum_univ_two,hu] at hx
  change Newton.density (1+1) (Hext ε) u = _
  rw [ha.density_eq]
  have hq (i j : Fin 2) : Newton.form (Hext ε) u.val (a i) (a j) =
      (if i = j then 1 else 0) + ε * (u.val 1 * (2 * a j 2 * a i 2)) := by
    simp [form_Hext,form_cubic,cubic,hu,ha.orth]
  simp only [hq,Newton.tensor,Newton.diag,Newton.scalar,Newton.step, Fin.sum_univ_two]
  norm_num
  linear_combination 2 * ε * u.val 1 * hx

end Orlicz.Counter
