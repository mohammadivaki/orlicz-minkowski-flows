import Orlicz.RegularityCalculus

/-! # Differentiating a sum of squares in a principal frame -/

noncomputable section
namespace Orlicz.Regularity.Frame

variable {Y : Type} {n : ℕ} {D : Frame n Y} {u v t s : Y → ℝ} {a b c d : Y → Fin n → ℝ}

structure Derivatives (D : Frame n Y) (u t : Y → ℝ) (a b : Y → Fin n → ℝ) : Prop where
  smooth : D.smooth u
  time : ∀ x, D.dt u x = t x
  grad : ∀ x i, D.G u x i = a x i
  hess : ∀ x i, D.H u x i = b x i

namespace Derivatives

private theorem unique (D : Frame n Y) (x : Y) : UniqueDiffWithinAt ℝ (D.side x) 0 := by
  unfold side
  split
  · exact uniqueDiffWithinAt_Ici _
  · exact uniqueDiffWithinAt_Iic _

theorem zero (D : Frame n Y) : D.Derivatives (fun _ => 0) 0 0 0 := by
  refine ⟨D.const _, fun x => ?_, fun x i => (D.constD 0 x i).2.1,
    fun x i => (D.constD 0 x i).2.2⟩
  exact ((hasDerivAt_const (0:ℝ) (0:ℝ)).hasDerivWithinAt).derivWithin (unique D x)

theorem add (h : D.Derivatives u t a b) (k : D.Derivatives v s c d) :
    D.Derivatives (fun x => u x + v x) (fun x => t x + s x)
      (fun x i => a x i + c x i) (fun x i => b x i + d x i) := by
  have he : (fun x => u x + v x) = fun x => u x - (0 - v x) := by simp
  rw [he]
  have hg := D.sub (D.const 0) k.smooth
  refine ⟨D.sub h.smooth hg, fun x => ?_, fun x i => ?_, fun x i => ?_⟩
  · rw [← he, ← h.time, ← k.time]
    exact ((h.smooth.2.1 x).hasDerivWithinAt.add (k.smooth.2.1 x).hasDerivWithinAt).derivWithin
      (unique D x)
  · rw [(D.subD h.smooth hg x i).2.1, (D.subD (D.const 0) k.smooth x i).2.1,
      (D.constD 0 x i).2.1, h.grad, k.grad]
    ring
  · rw [(D.subD h.smooth hg x i).2.2, (D.subD (D.const 0) k.smooth x i).2.2,
      (D.constD 0 x i).2.2, h.hess, k.hess]
    ring

theorem sum {ι : Type} (I : Finset ι) {U T : ι → Y → ℝ}
    {A B : ι → Y → Fin n → ℝ} (h : ∀ j, D.Derivatives (U j) (T j) (A j) (B j)) :
    D.Derivatives (fun x => ∑ j ∈ I, U j x) (fun x => ∑ j ∈ I, T j x)
      (fun x i => ∑ j ∈ I, A j x i) (fun x i => ∑ j ∈ I, B j x i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using! zero D
  | @insert j I hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j).add ih

theorem half_square (h : D.smooth u) :
    D.Derivatives (fun x => u x ^ 2 / 2) (fun x => u x * D.dt u x)
      (fun x i => u x * D.G u x i)
      (fun x i => D.G u x i ^ 2 + u x * D.H u x i) := by
  have he : (fun x => u x ^ 2 / 2) = fun x => (u x * u x) * (1/2) := by
    funext x
    ring
  rw [he]
  have hc := D.const (1/2)
  have hg := D.mul h h
  refine ⟨D.mul hg hc, fun x => ?_, fun x i => ?_, fun x i => ?_⟩
  · rw [← he]
    exact (((h.2.1 x).hasDerivWithinAt.pow 2).div_const 2).congr_deriv
      (by simp [D.τ₀, dt]; ring) |>.derivWithin (unique D x)
  · rw [(D.mulD hg hc x i).2.1, (D.mulD h h x i).2.1, (D.constD _ x i).2.1]
    ring
  · rw [(D.mulD hg hc x i).2.2, (D.mulD h h x i).2.2, (D.constD _ x i).2.2,
      (D.constD _ x i).2.1]
    ring

end Derivatives

theorem norm_square (D : Frame n Y) {U : Fin n → Y → ℝ} (h : D.smooth u)
    (hu : ∀ j, D.smooth (U j)) :
    D.Derivatives (fun x => (u x ^ 2 + ∑ j, U j x ^ 2) / 2)
      (fun x => u x * D.dt u x + ∑ j, U j x * D.dt (U j) x)
      (fun x i => u x * D.G u x i + ∑ j, U j x * D.G (U j) x i)
      (fun x i => D.G u x i ^ 2 + u x * D.H u x i +
        ∑ j, (D.G (U j) x i ^ 2 + U j x * D.H (U j) x i)) := by
  simp only [add_div, Finset.sum_div]
  exact (Derivatives.half_square h).add
    (Derivatives.sum Finset.univ (fun j => Derivatives.half_square (hu j)))

end Orlicz.Regularity.Frame
