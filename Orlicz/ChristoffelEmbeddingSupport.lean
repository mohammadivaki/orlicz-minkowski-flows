import Orlicz.Christoffel
import Orlicz.EmbeddingLabels
import ParabolicCurvature.LabelsExtension

/-! # The speed of (5.1) along the global solution of (5.2)

The support of the initial sphere is constant. We use the smooth radial
extension of the evolving supports, including an extension across t = 0.
At each time we order the radii only pointwise.
-/

noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open ParabolicCurvature ParabolicCurvature.Analysis ParabolicCurvature.Evolution

namespace Orlicz.Christoffel

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 850000

variable {n k : ℕ} {a b p t T : ℝ} {F : (Fin n → ℝ) → ℝ}
    {f : Ambient n → ℝ} {P : Point n → ℝ} {u : ℝ → Ambient n → ℝ}

namespace Motion

structure Family (P : Point n → ℝ) (u : ℝ → Ambient n → ℝ) where
  s : ℝ → Ambient n → ℝ
  B : ℝ → WeakLimit.Support (Ambient n) n
  smooth : ∀ t, 0 ≤ t → ∀ x : Directions n, ContDiffAt ℝ ∞ s.uncurry (t,x.val)
  agrees : ∀ t, 0 ≤ t → s t = u t
  support : ∀ t, 0 ≤ t → (B t).s = s t
  strict : ∀ t, 0 ≤ t → (B t).Strict
  domain : ∀ t, 0 ≤ t → ∀ x : Directions n, data (s t) x.val ∈ rootDomain n
  equation : ∀ t, 0 ≤ t → ∀ x : Directions n, Space.dt s t x.val = P (data (s t) x.val)

theorem family (E : Speed k p f F P) (S : Global P (rootDomain n) u) :
    Nonempty (Family P u) := by
  obtain ⟨s,hs,he⟩ := S.extension (rootDomain_open n) E.smooth
  have ht (t : ℝ) (h : 0 ≤ t) : 0 < t+1 := add_pos_of_nonneg_of_pos h zero_lt_one
  have hd (t) (h : 0 ≤ t) (x : Directions n) : data (s t) x.val ∈ rootDomain n := by
    rw [he h]
    exact ((S _ (ht t h)).eqn _ ⟨h,(lt_add_one _).le⟩ x).1
  have hm (t : ℝ) (h : 0 ≤ t) : ∃ B : WeakLimit.Support (Ambient n) n,
      B.s = s t ∧ B.Strict :=
    support_model (fun x => (hs t h x).comp (f:=fun y => (t,y)) x.val
      (contDiffAt_const.prodMk contDiffAt_id)) (fun x => (hd t h x).2)
  choose C hC using fun t => hm (max 0 t) (le_max_left _ _)
  have hc (t) (h : 0 ≤ t) : (C t).s = s t := by rw [(hC t).1,max_eq_right h]
  refine ⟨s,C,hs,fun _ h => he h,hc,fun t _ => (hC t).2,hd,?_⟩
  intro t h x
  have hu := ht t h
  have hI : t ∈ Icc 0 (t+1) := ⟨h,(lt_add_one _).le⟩
  have hv := ((S _ hu).eqn _ hI x).2
  have hd' := (Space.has_dt ((hs t h x).differentiableAt (by simp))).hasDerivWithinAt
    (s:=Icc 0 (t+1))
  have hz : HasDerivWithinAt (fun r => u r x.val) (Space.dt s t x.val) (Icc 0 (t+1)) t :=
    hd'.congr (fun _ hr => congrFun (he hr.1).symm _) (congrFun (he h).symm _)
  have hh : P (data (s t) x.val) = P (data (u t) x.val) := by rw [he h]
  rw [hh]
  exact (uniqueDiffOn_Icc hu t hI).eq_deriv _ hz hv

/-- The factor 1/F_*^k is evaluated on the principal curvatures. -/
def normalSpeed (k : ℕ) (p : ℝ) (f : Ambient n → ℝ) (F : (Fin n → ℝ) → ℝ)
    (x : Ambient n) (y : Directions n) (κ : Fin n → ℝ) :=
  f y.val * ⟪x,y.val⟫ ^ (2-p) / (inverseCurvature F κ)^k

end Motion

end Orlicz.Christoffel
