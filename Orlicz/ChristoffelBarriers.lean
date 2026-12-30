import Orlicz.ChristoffelSpeed

/-! # The initial sphere and the support bounds in Steps 1 and 2 -/

noncomputable section

open Set Filter Topology
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open ParabolicCurvature ParabolicCurvature.Analysis ParabolicCurvature.Evolution

namespace Orlicz.Christoffel

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000

variable {n k : ℕ} {a b p t T : ℝ} {F : (Fin n → ℝ) → ℝ}
    {f : Ambient n → ℝ} {P : Point n → ℝ} {u : ℝ → Ambient n → ℝ}

/-- The signs of the normal speed on the two comparison spheres. -/
structure Spheres (P : Point n → ℝ) (a b : ℝ) : Prop where
  inner : 0 < a
  order : a < b
  small : ∀ x : Directions n, 0 < P (data (fun _ => a) x.val)
  large : ∀ x : Directions n, P (data (fun _ => b) x.val) < 0

theorem Speed.on_ball (E : Speed k p f F P) (H : Assumption51 F)
    (ha : 0 < a) (x : Directions n) :
    P (data (fun _ => a) x.val) = (a ^ (k - p) * f x.val * a - 1) * a := by
  rw [E.value _ (ball_mem (rootDomain_contains n) ha x) _ (constant_radii ha x) (unit_norm x),
    H.ball ha]
  change f x.val * a ^ ((2:ℝ)-p) * a ^ k - a = _
  rw [show (2:ℝ)-p = -p+1+1 by ring,Real.rpow_add_one ha.ne',Real.rpow_add_one ha.ne',
    sub_eq_add_neg (k:ℝ),Real.rpow_add ha,Real.rpow_natCast]
  ring

theorem initial_sphere (E : Speed k p f F P) (H : Assumption51 F) (hf : PositiveSmooth f)
    (hp : (k:ℝ)+1 < p) : ∃ a b, Spheres P a b := by
  let _ := directions_nonempty n
  obtain ⟨a,b,ha,hab,hl,hu⟩ :=
    homogeneous_barriers (n:=1) one_pos (show (k:ℝ)-p < -1 by linarith) hf.continuous hf.positive
  have hb := ha.trans hab
  refine ⟨a,b,ha,hab,fun x => ?_,fun x => ?_⟩
  · rw [E.on_ball H ha]
    exact mul_pos (sub_pos.mpr (by simpa using (div_lt_iff₀ ha).mp (hl x))) ha
  · rw [E.on_ball H hb]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr (by simpa using (lt_div_iff₀ hb).mp (hu x))) hb

theorem support_bounds (E : Speed k p f F P) (B : Spheres P a b)
    (S : Analysis.Flow P (rootDomain n) (Icc 0 T) u) (h₀ : u 0 = fun _ => a)
    (ht : t ∈ Icc 0 T) (x : Directions n) :
    u t x.val ∈ Icc a b ∧ ‖position (data (u t) x.val)‖ ∈ Icc a b := by
  have strict (r) (hr : r ∈ Icc 0 T) (y : Directions n) := (S.eqn r hr y).1.2
  have hl (c : ℝ) (hc : 0 < c) (r) (hr : r ∈ Icc 0 T) :
      Linked (rootDomain n) (u r) (fun _ => c) :=
    strict_linked (rootDomain_contains n) (strict r hr) (fun y =>
      (ball_mem (rootDomain_contains n) hc y).2)
  have low : a ≤ u t x.val := by
    have hh := compare_constant S (rootDomain_open n) E.smooth E.elliptic (hl _ B.inner)
      (α:=-1) (by simp [h₀]) (by simpa using fun y => (B.small y).le) ⟨t,ht⟩ x
    simpa using hh
  have up (y : Directions n) : u t y.val ≤ b := by
    have hh := compare_constant S (rootDomain_open n) E.smooth E.elliptic
      (hl _ (B.inner.trans B.order)) (α:=1) (by simp [h₀,B.order.le])
      (by simpa using fun z => (B.large z).le) ⟨t,ht⟩ y
    simpa using hh
  obtain ⟨M,hM,hm⟩ := support_model (S.smooth ht) (strict t ht)
  rw [← hM,data_position]
  rw [← hM] at low up
  exact (first_order_flat hm B.inner up x low).2

end Orlicz.Christoffel
