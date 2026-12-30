import Orlicz.CounterTimeBoard

/-! # Uniform bounds on the ball of the contraction -/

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

open MeasureTheory ParabolicCurvature ParabolicCurvature.Evolution
open Spectrum (t₁)

variable {ε K M D L r ρ δ E : ℝ} {F : ℝ → Pair} {p : ℝ × ℝ}
    {A : Plan α T} {C : Chart.Implicit α 0} {hT : 0 < T}
    {P : Jets 2 α T → Round 2 α T} {m : ℕ} {s : State α}


structure Constants (M D L K : ℝ) : Prop where
  positive : 1 ≤ K
  zone : M ≤ K
  post : L ≤ K
  source : sourceK M * D ≤ K
  slope : slopeK M * D ≤ K
  projection : M * D^2 ≤ K

theorem constants (M D L : ℝ) : ∃ K : ℝ, Constants M D L K := by
  obtain ⟨K,h⟩ := (show ∀ᶠ K : ℝ in atTop, 1 ≤ K ∧ M ≤ K ∧ L ≤ K ∧ sourceK M * D ≤ K ∧
      slopeK M * D ≤ K ∧ M * D^2 ≤ K from
    (eventually_ge_atTop _).and ((eventually_ge_atTop _).and ((eventually_ge_atTop _).and
      ((eventually_ge_atTop _).and ((eventually_ge_atTop _).and
        (eventually_ge_atTop _)))))).exists
  exact ⟨K,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2⟩

def init (ε : ℝ) (s : State α) : Jets 2 α T :=
  Static (s.2.1 • Chart.lift α ε s.1 + s.2.2)

def outJet (A : Plan α T) (ε : ℝ) (P : Jets 2 α T → Round 2 α T)
    (K : ℝ) (m : ℕ) (s : State α) :=
  result P (A.Z (ε,s.1)) (A.B (ε,s.1)) (A.W (ε,s.1)) (init ε s) K (err (m+2) s.1.1)

def advance (A : Plan α T) (C : Chart.Implicit α 0) (hT : 0 < T) (ε : ℝ)
    (P : Jets 2 α T → Round 2 α T) (K : ℝ) (m : ℕ) (s : State α) : State α :=
  C.chart ε s.1 (trace (t₁ hT) (outJet A ε P K m s))

structure Ready (A : Plan α T) (C : Chart.Implicit α 0) (hT : 0 < T)
    (ε : ℝ) (P : Jets 2 α T → Round 2 α T) (F : ℝ → Pair) (K r : ℝ)
    (m : ℕ) (s : State α) : Prop where
  cont : ContinuousAt A.W (ε,s.1)
  acts : Acts (rate (A.G ε) (base ε s.1)) (A.B (ε,s.1))
  solve : LinearSolves (rate (A.G ε) (base ε s.1)) (A.W (ε,s.1))
  contraction : Contract A hT (ε,s.1)
  chart : C.Bounds ε s.1 K r
  radial : s.1.1 ∈ Ico 0 R
  admissible : Time.admissible ε s.1 s.2.2
  available : Available P (A.Z (ε,s.1)) (A.B (ε,s.1)) (A.W (ε,s.1)) (init ε s)
    K (err m s.1.1) (err (m+2) s.1.1)
  ball : radius K * err (m+2) s.1.1 ≤ r
  inside : ∀ b : Jets 2 α T, ‖b‖ ≤ r → ∀ q, (A.Z (ε,s.1)+b) q ∈ rootDomain 2 ∧
    P (A.Z (ε,s.1)+b) q = actual (A.G ε) (Counter.speed F) ((A.Z (ε,s.1)+b) q)
  projected : ‖Chart.center α ε s.1 (trace (t₁ hT) (A.W (ε,s.1) (P (A.Z (ε,s.1))))) -
    T • (velocity ε F s.1 0,velocity ε F s.1 1)‖ ≤ K * err m s.1.1 ^ 2

theorem init_bound (ε : ℝ) (h : ‖Chart.lift α ε s.1‖ + 1 ≤ M)
    (hβ : |s.2.1| ≤ E) (hw : ‖s.2.2‖ ≤ E) : ‖init (T:=T) ε s‖ ≤ M * E := by
  let a := Chart.lift α ε s.1
  apply (Static.le_of_opNorm_le norm_Static _).trans
  rw [one_mul]
  apply (norm_add_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs]
  exact ((add_le_add (mul_le_mul_of_nonneg_right hβ (norm_nonneg _)) hw).trans_eq
    (show E*‖a‖+E = (‖a‖+1)*E by ring)).trans
      (mul_le_mul_of_nonneg_right h ((norm_nonneg _).trans hw))

structure SmallRadius (F : ℝ → Pair) (D K r : ℝ) (m : ℕ) (x : ℝ) : Prop where
  positive : 0 < x
  scale : Scale F x (D * err m x)
  tiny : Time.tiny K (err (m+2) x)
  radius : Time.radius K * err (m+2) x ≤ r
  le : err m x ≤ err (m+2) x

theorem small_radius (h : ∀ᶠ x in 𝓝[>] (0:ℝ), Scale F x (D * err m x))
    (K : ℝ) (hr : 0 < r) :
    ∀ᶠ x in 𝓝[>] (0:ℝ), SmallRadius F D K r m x := by
  have ha := (err_tendsto (m+2)).const_mul (K * (K * (1 + radius K)))
  have hb := (err_tendsto (m+2)).const_mul (radius K)
  rw [mul_zero] at ha hb
  filter_upwards [h,Ioo_mem_nhdsGT zero_lt_one,ha.eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),hb.eventually (gt_mem_nhds hr)] with x he hx ha hb
  exact ⟨hx.1,he,ha.le,hb.le,Vol.err_le (by omega) hx.1 hx.2.le⟩

theorem Zone.ready (H : Zone A C hT ε M r s.1)
    (hε : Small ε) (hα : 0 < α) (hF : Perturbation F)
    (ht : SmallRadius F D K r m s.1.1) (hk : Constants M D L K)
    (hP : Near (rootDomain 2) (actual (A.G ε) (Counter.speed F)) (A.Z (ε,0)) P ρ L)
    (hr : 0 < r) (hr' : r+r ≤ ρ)
    (hβ : |s.2.1| ≤ err (m+2) s.1.1) (hw : ‖s.2.2‖ ≤ err (m+2) s.1.1)
    (hs : admissible ε s.1 s.2.2) : Ready A C hT ε P F K r m s := by
  have hx : s.1.1 ∈ Ico 0 R := ⟨ht.positive.le,H.radius⟩
  have hz : ‖A.Z (ε,s.1)-A.Z (ε,0)‖ ≤ ρ := H.close.trans (by linarith)
  have he : Evaluation ε s.1.1 s.1.2 (A.G ε) F (A.Z (ε,s.1)) (A.B (ε,s.1)) P :=
    ⟨A.value (ε,s.1),H.acts,hP.value _ hz,hP.rate _ hz⟩
  obtain ⟨hh,hj⟩ := he.estimate hε hx (A.operator hε) hF hα ht.scale H.data H.linear
  have hd := (err_pos m ht.positive).le
  have he' := (err_pos (m+2) ht.positive).le
  refine ⟨H.cont,H.acts,H.solve,H.contraction,H.chart.mono hk.zone le_rfl,hx,hs,
    ⟨⟨hk.positive,hd,H.response.trans hk.zone,H.linear.trans hk.zone,?_,
       hP.smooth.differentiable (by simp),?_,?_⟩,
      ht.le,(init_bound ε H.seed hβ hw).trans (mul_le_mul_of_nonneg_right hk.zone he'),ht.tiny⟩,
    ht.radius,?_,?_⟩
  · rw [← mul_assoc] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right hk.source hd)
  · rw [← mul_assoc] at hj
    exact hj.trans (mul_le_mul_of_nonneg_right hk.slope hd)
  · intro b
    exact (hP.variation _ hz _).trans (mul_le_mul_of_nonneg_right hk.post (norm_nonneg _))
  · intro b hb q
    have hu : ‖A.Z (ε,s.1)+b-A.Z (ε,0)‖ ≤ ρ := by
      rw [add_sub_right_comm]
      exact (norm_add_le _ _).trans ((add_le_add H.close hb).trans hr')
    exact ⟨hP.inside _ hu q,hP.value _ hu q⟩
  · have hh' := H.project hx F hF _ ht.scale _ (he.rhs hε hx (A.operator hε) hF)
    rw [mul_pow,← mul_assoc] at hh'
    exact hh'.trans (mul_le_mul_of_nonneg_right hk.projection (sq_nonneg _))

end Orlicz.Counter.Time
