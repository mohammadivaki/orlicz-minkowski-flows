import Orlicz.CounterVolForceBound

/-! # The translation component of the forcing in the time map -/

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


theorem matrix_error {a b d D M x y X Y : ℝ} (hT : 0 < T)
    (ha : |a| ≤ M) (hb : |b| ≤ M) (hx : |x + X| ≤ D * d^2) (hy : |y + Y| ≤ D * d^2) :
    |a * (T*x) + b * (T*y) - T * (-(a*X + b*Y))| ≤ T*(2*M*D)*d^2 := by
  rw [show a * (T*x) + b * (T*y) - T * (-(a*X + b*Y)) =
    T * (a * (x+X) + b * (y+Y)) by ring,abs_mul,abs_of_pos hT]
  have hm := (abs_nonneg _).trans ha
  have ha' : |a * (x+X)| ≤ M * (D*d^2) := by
    rw [abs_mul]
    exact mul_le_mul ha hx (abs_nonneg _) hm
  have hb' : |b * (y+Y)| ≤ M * (D*d^2) := by
    rw [abs_mul]
    exact mul_le_mul hb hy (abs_nonneg _) hm
  exact (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ha' hb')) hT.le).trans_eq
    (by ring)

end Force

open Force in
theorem project_force (hε : Small ε) (hα : 0 < α) (hα₁ : α < 1) (hT : 0 < T)
    (A : Plan α T) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ p in 𝓝 (0:ℝ × ℝ), p.1 ∈ Ico 0 R →
      ∀ F : ℝ → Pair, Perturbation F → ∀ d, Scale F p.1 d → ∀ b : Round 2 α T,
      (∀ z, b z = Hp ε p.1 p.2 z.val.space * (Counter.speed F (Hp ε p.1 p.2 z.val.space)-1)) →
      Acts (rate (A.G ε) (base ε p)) (A.B (ε,p)) →
      LinearSolves (rate (A.G ε) (base ε p)) (A.W (ε,p)) →
      ‖Chart.center α ε p (trace (Spectrum.t₁ hT) (A.W (ε,p) b)) -
        T • (U (Gram ε) (Counter.W ε F) p.1 p.2 0,U (Gram ε) (Counter.W ε F) p.1 p.2 1)‖ ≤ K * d^2 := by
  obtain ⟨M,hM,hn⟩ := near hε
  let K := T * (2*M*Force.factor ε M)
  refine ⟨max 1 K,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  filter_upwards [hn] with p hp
  obtain ⟨hg,hb,hi⟩ := hp
  intro hx F hF d hs b he _ hW
  have hr := response hε hα hα₁ hT A hg (Ico_subset_Icc_self hx) (src_cont hF hg) b he hW
  have he' (i : Fin 2) :
      |Chart.entry α ε p i (trace (Spectrum.t₁ hT) (A.W (ε,p) b)) -
        T * U (Gram ε) (Counter.W ε F) p.1 p.2 i| ≤ K * d^2 := by
    rw [Chart.entry_apply,hr,hr,Force.velocity hF]
    exact matrix_error hT (hi i 0) (hi i 1) (error hε hg hx hF hs 0 (hb 0))
      (error hε hg hx hF hs 1 (hb 1))
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  exact max_le (he' 0) (he' 1)

end Time

end Orlicz.Counter
