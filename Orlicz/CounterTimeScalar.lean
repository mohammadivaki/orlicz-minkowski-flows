import Orlicz.CounterTimeScale
import Orlicz.CounterTimePost

/-! # The speed and its first derivative on the band of support values -/

noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff NNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical ChristoffelMinkowski.Short
open TauCeti TauCeti.ParabolicSpaceTime
open ParabolicCurvature.Analysis

namespace Orlicz.Counter.Time

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000

attribute [local instance] derivativesGroup derivativesSpace bilinearGroup bilinearSpace
  dualGroup dualSpace derivativesFinite

variable {α : ℝ≥0} {T : ℝ} {n : ℕ}

variable {F : ℝ → Pair} {s x d M : ℝ}

def χ (F : ℝ → Pair) (s : ℝ) := Counter.speed F s - 1

theorem speed_eq (F : ℝ → Pair) (hs : s ∈ Icc (1/2:ℝ) (3/2)) :
    Counter.speed F s = 1 / (1 + deriv (J F) s) := by
  rw [← speed_identity F hs,one_div,one_div,inv_inv]

theorem denominator (h : Perturbation F) (s : ℝ) : 1/2 < 1 + deriv (J F) s := by
  linarith [(abs_lt.mp (h.small s)).1]

theorem speed_bound (h : Perturbation F) (hs : s ∈ Ioo (1/2:ℝ) (3/2)) :
    |Counter.speed F s| ≤ 2 := by
  rw [speed_eq F (Ioo_subset_Icc_self hs),abs_of_pos (one_div_pos.mpr
    (by linarith [denominator h s]))]
  exact (div_le_iff₀ (by linarith [denominator h s] : 0 < 1 + deriv (J F) s)).mpr
    (by linarith [denominator h s])

theorem speed_first (h : Perturbation F) (hs : s ∈ Ioo (1/2:ℝ) (3/2)) :
    HasDerivAt (Counter.speed F)
      (-(deriv (deriv (J F)) s * Counter.speed F s * Counter.speed F s)) s := by
  have hh := (contDiff_infty_iff_deriv.mp (J_smooth h.smooth)).2
  have hd := ((hh.differentiable (by simp) s).hasDerivAt.const_add 1)
  have hn : 1 + deriv (J F) s ≠ 0 := by linarith [denominator h s]
  have hg : ∀ᶠ u in 𝓝 s, u ∈ Ioo (1/2:ℝ) (3/2) := isOpen_Ioo.mem_nhds hs
  apply (((hasDerivAt_const s (1:ℝ)).div hd hn).congr_of_eventuallyEq
    (hg.mono (fun u hu => speed_eq F (Ioo_subset_Icc_self hu)))).congr_deriv
  rw [speed_eq F (Ioo_subset_Icc_self hs)]
  field_simp
  ring

theorem speed_second (h : Perturbation F) (hs : s ∈ Ioo (1/2:ℝ) (3/2)) :
    HasDerivAt (deriv (Counter.speed F))
      (-((deriv (deriv (deriv (J F))) s * Counter.speed F s +
         deriv (deriv (J F)) s * deriv (Counter.speed F) s) * Counter.speed F s +
         deriv (deriv (J F)) s * Counter.speed F s * deriv (Counter.speed F) s)) s := by
  have hh := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp (J_smooth h.smooth)).2).2
  have h₁ := (speed_first h hs).differentiableAt.hasDerivAt
  have h₂ := (hh.differentiable (by simp) s).hasDerivAt
  apply (((h₂.mul h₁).mul h₁).neg).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hs] with u hu using (speed_first h hu).deriv

theorem Scale.zeroth (S : Scale F x d) (h : Perturbation F) (hx : x < R) (hs : s ∈ band x) :
    |χ F s| ≤ 2*d := by
  have he : χ F s = -(Counter.speed F s * deriv (J F) s) := by
    have hn : 1 + deriv (J F) s ≠ 0 := by linarith [denominator h s]
    rw [χ,speed_eq F (Ioo_subset_Icc_self (band_inside hx hs))]
    field_simp
    ring
  rw [he,abs_neg,abs_mul]
  exact mul_le_mul (speed_bound h (band_inside hx hs)) (S.first s hs)
    (abs_nonneg _) (by norm_num)

theorem Scale.slope (S : Scale F x d) (h : Perturbation F) (hx : x < R) (hs : s ∈ band x) :
    |deriv (Counter.speed F) s| ≤ 4*d := by
  have hb := speed_bound h (band_inside hx hs)
  rw [(speed_first h (band_inside hx hs)).deriv,abs_neg,abs_mul,abs_mul]
  have := S.positive
  apply (mul_le_mul (mul_le_mul (S.second s hs) hb (abs_nonneg _) this)
    hb (abs_nonneg _) (by positivity)).trans_eq
  ring

theorem Scale.curve (S : Scale F x d) (h : Perturbation F) (hx : x < R) (hs : s ∈ band x) :
    |deriv (deriv (Counter.speed F)) s| ≤ 20*d := by
  have hb := speed_bound h (band_inside hx hs)
  have he := S.slope h hx hs
  have hd := S.positive
  have hs' : |deriv (deriv (J F)) s| ≤ 1 := (S.second s hs).trans S.small
  rw [(speed_second h (band_inside hx hs)).deriv,abs_neg]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul (_ * _),abs_mul]
  have hi : |deriv (deriv (deriv (J F))) s * Counter.speed F s +
       deriv (deriv (J F)) s * deriv (Counter.speed F) s| ≤ d*2+1*(4*d) :=
    (abs_add_le (deriv (deriv (deriv (J F))) s * Counter.speed F s)
    (deriv (deriv (J F)) s * deriv (Counter.speed F) s)).trans (by
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_mul (S.third s hs) hb (abs_nonneg _) hd)
        (mul_le_mul hs' he (abs_nonneg _) zero_le_one))
  exact (add_le_add (mul_le_mul hi hb (abs_nonneg _) (by positivity))
    (mul_le_mul (mul_le_mul hs' hb (abs_nonneg _) zero_le_one) he (abs_nonneg _)
      (by norm_num))).trans_eq (by ring)

variable {X : Type} [MetricSpace X]

theorem composed_bound {u : HolderSpace α X ℝ} {a b : ℝ} {φ : ℝ → ℝ}
    (hα : 0 < α) (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : ∀ p : X, u p ∈ band x)
    (hφ : ∀ s ∈ band x, DifferentiableAt ℝ φ s)
    (hc : ∀ s ∈ band x, |φ s| ≤ a) (hd : ∀ s ∈ band x, |deriv φ s| ≤ b) :
    ∃ v : HolderSpace α X ℝ, (∀ p, v p = φ (u p)) ∧ ‖v‖ ≤ a + b*‖u‖ := by
  apply holder_of_bounds hα (fun p => φ (u p)) ha (mul_nonneg hb (norm_nonneg _))
    (fun p => hc _ (hu p))
  intro p q
  have he := (convex_Icc _ _).norm_image_sub_le_of_norm_deriv_le hφ hd (hu q) (hu p)
  rw [← dist_eq_norm,← dist_eq_norm] at he
  rw [mul_assoc]
  exact he.trans (mul_le_mul_of_nonneg_left (u.holderWith_nnnorm.dist_le _ _) hb)

theorem Scale.holder {u : HolderSpace α X ℝ} (S : Scale F x d)
    (h : Perturbation F) (hx : x < R) (hα : 0 < α) (hu : ∀ p : X, u p ∈ band x) :
    ∃ A B : HolderSpace α X ℝ, (∀ p, A p = χ F (u p)) ∧
      (∀ p, B p = deriv (Counter.speed F) (u p)) ∧
      ‖A‖ ≤ (2+4*‖u‖)*d ∧ ‖B‖ ≤ (4+20*‖u‖)*d := by
  have hd := S.positive
  obtain ⟨A,hA,hA'⟩ := composed_bound (φ:=χ F) (a:=2*d) (b:=4*d) hα
    (by positivity) (by positivity) hu
    (fun s hs => (speed_first h (band_inside hx hs)).differentiableAt.sub_const _)
    (fun s hs => S.zeroth h hx hs) (fun s hs => by
      unfold χ; rw [deriv_sub_const]
      exact S.slope h hx hs)
  obtain ⟨B,hB,hB'⟩ := composed_bound (φ:=deriv (Counter.speed F)) (a:=4*d) (b:=20*d)
    hα (by positivity) (by positivity) hu
    (fun s hs => (speed_second h (band_inside hx hs)).differentiableAt)
    (fun s hs => S.slope h hx hs) (fun s hs => S.curve h hx hs)
  exact ⟨A,B,hA,hB,hA'.trans_eq (by ring),hB'.trans_eq (by ring)⟩

end Orlicz.Counter.Time
