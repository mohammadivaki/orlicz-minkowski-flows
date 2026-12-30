import Orlicz.ChristoffelControl

/-! # The time integral in Step 7 -/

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

open MeasureTheory

theorem positive_speed (E : Speed k p f F P) (H : Assumption51 F)
    (hp : (k:ℝ)+1 < p) (A : Spheres P a b) (hu : u 0 = fun _ => a)
    (S : Global P (rootDomain n) u) (ht : 0 ≤ t) (x : Directions n) :
    0 < P (data (u t) x.val) := by
  obtain ⟨m,M,hm,hM,hi⟩ := initial_quotients E A
  have hh := S (t+1) (add_pos_of_nonneg_of_pos ht one_pos)
  have he (y : Directions n) : quotient P u 0 y.val ∈ Icc m M := by
    rw [quotient_val,hu]
    exact hi y
  have h := lower_quotient E H hp hh hm hM he ⟨ht,lt_add_one _⟩ x
  have hx : 0 < u t x.val := (hh.eqn _ ⟨ht,(lt_add_one _).le⟩ x).1.2.1
  rwa [quotient_val,lt_div_iff₀ hx,zero_mul] at h

theorem step_seven (E : Speed k p f F P) (H : Assumption51 F)
    (hp : (k:ℝ)+1 < p) (A : Spheres P a b) (hu : u 0 = fun _ => a)
    (S : Global P (rootDomain n) u) (x : Directions n) :
    ∃ c ∈ Icc a b, Tendsto (fun t => u t x.val) atTop (𝓝 c) ∧
      IntegrableOn (fun t => P (data (u t) x.val)) (Ioi 0) ∧
      (∫ t in Ioi (0:ℝ), P (data (u t) x.val)) = c - a := by
  have hr (y : Directions n) (r : ℝ) (hr : 0 < r) := positive_speed E H hp A hu S hr.le y
  have hg : Signed P u := fun y => Or.inr fun r hr' => (hr y r hr').le
  have hb (t : ℝ) (ht : 0 < t) := (support_bounds E A (S (t+1) (add_pos ht one_pos)) hu
    ⟨ht.le,(lt_add_one _).le⟩ x).1
  obtain ⟨d,hd⟩ := energy_has_limit (f:=fun t => -u t x.val)
    (d:=fun t => -P (data (u t) x.val))
    (fun t ht => (S.derivative x t ht).neg) (fun t ht => neg_nonpos.mpr (hr x t ht).le)
    ⟨-b,by
      rintro _ ⟨t,ht,rfl⟩
      exact neg_le_neg (hb t ht).2⟩
  have hc : Tendsto (fun t => u t x.val) atTop (𝓝 (-d)) := by
    simpa only [neg_neg] using hd.neg
  have hl := isClosed_Icc.mem_of_tendsto hc ((eventually_gt_atTop (0:ℝ)).mono hb)
  have he := S.speed_integral hg x hc
  rw [hu] at he
  exact ⟨_,hl,hc,he⟩

end Orlicz.Christoffel
