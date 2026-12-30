import Orlicz.CounterTimeResidual
import Orlicz.CounterTimeCoordinates
import Orlicz.CounterTimeMap
import Orlicz.CounterChart
import Orlicz.CounterPlan
import Orlicz.CounterTangent
import Orlicz.CounterVolForce

/-! # The translation neighborhood chosen before the flat perturbation -/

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

def Contract (A : Plan α T) (hT : 0 < T) (q : Parameter) : Prop :=
  ∀ b : Space 2 α, (∃ w, Represents b w) → Symmetric (Chart.value α b) →
    Chart.P α q.1 q.2 b = b →
      ‖trace (t₁ hT) (linear (A.B q) (A.W q) (Static b))‖ ≤ ‖b‖/4

def velocity (ε : ℝ) (F : ℝ → Pair) (p : ℝ × ℝ) := U (Gram ε) (Counter.W ε F) p.1 p.2

structure Zone (A : Plan α T) (C : Chart.Implicit α 0) (hT : 0 < T)
    (ε M r : ℝ) (p : ℝ × ℝ) : Prop where
  cont : ContinuousAt A.W (ε,p)
  acts : Acts (rate (A.G ε) (base ε p)) (A.B (ε,p))
  solve : LinearSolves (rate (A.G ε) (base ε p)) (A.W (ε,p))
  contraction : Contract A hT (ε,p)
  chart : C.Bounds ε p M r
  linear : ‖A.B (ε,p)‖ ≤ M
  response : ‖A.W (ε,p)‖ ≤ M
  data : ‖A.Z (ε,p)‖ ≤ M
  seed : ‖Chart.lift α ε p‖ + 1 ≤ M
  close : ‖A.Z (ε,p) - A.Z (ε,0)‖ ≤ r
  radius : p.1 < R
  project : p.1 ∈ Ico 0 R → ∀ F, Perturbation F → ∀ d, Scale F p.1 d →
    ∀ b : Round 2 α T, (∀ z, b z = Hp ε p.1 p.2 z.val.space *
        (Counter.speed F (Hp ε p.1 p.2 z.val.space)-1)) →
      ‖Chart.center α ε p (trace (t₁ hT) (A.W (ε,p) b)) -
        T • (velocity ε F p 0,velocity ε F p 1)‖ ≤ M * d^2

def Localized (A : Plan α T) (ε ρ : ℝ) :=
  ∀ F, Perturbation F →
    ∃ (P : Jets 2 α T → Round 2 α T) (L : ℝ),
      Near (rootDomain 2) (actual (A.G ε) (Counter.speed F)) (A.Z (ε,0)) P ρ L

theorem localize (A : Plan α T) (hε : Small ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ Localized A ε ρ := by
  let B := Set.range (fun u : Directions 2 => data (base ε 0) u.val)
  have hc : IsCompact B := isCompact_range (continuous_iff_continuousAt.mpr fun x =>
    (data_cd (base_smooth ε 0) x).continuousAt.comp (f:=Subtype.val)
      continuous_subtypeVal.continuousAt)
  have hi : B ⊆ rootDomain 2 := Set.range_subset_iff.mpr (base_inside hε origin_x 0)
  have hz (q) : A.Z (ε,0) q ∈ B := ⟨q.val.space,(A.value (ε,0) q).symm⟩
  obtain ⟨ρ,hρ,h⟩ := uniform_post (rootDomain_open 2) hc hi hz
  exact ⟨ρ,hρ,fun _ hF => h _ (actual_operator (A.operator hε) (speed_smooth hF)).smooth⟩

theorem eventually_parameter {P : Parameter → Prop} (h : ∀ᶠ q in 𝓝 (0:Parameter), P q) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ᶠ p in 𝓝 (0:ℝ × ℝ), P (ε,p) := by
  rw [show (0:Parameter) = (0,0) from rfl,nhds_prod_eq] at h
  obtain ⟨a,ha,b,hb,h⟩ := eventually_prod_iff.mp h
  filter_upwards [ha.filter_mono nhdsWithin_le_nhds] with ε hε
  filter_upwards [hb] with p hp
  exact h hε hp

theorem zones (A : Plan α T) (C : Chart.Implicit α 0) (hα : 0 < α) (hα₁ : α < 1)
    (hT : 0 < T) (hs : ∀ᶠ q in 𝓝 (0:Parameter), Contract A hT q) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ M r ρ : ℝ, 1 ≤ M ∧ 0 < r ∧ r+r ≤ ρ ∧
      Localized A ε ρ ∧ ∀ᶠ p in 𝓝 (0:ℝ × ℝ), Zone A C hT ε M r p := by
  obtain ⟨K,t,hK,ht,hC⟩ := C.uniform hα hα₁.le origin_small
  have hb : ∀ᶠ q in 𝓝 (0:Parameter),
      ‖A.B q‖ ≤ ‖A.B 0‖ + 1 ∧ ‖A.W q‖ ≤ ‖A.W 0‖ + 1 ∧
      ‖A.Z q‖ ≤ ‖A.Z 0‖ + 1 ∧ ‖Chart.lift α q.1 q.2‖ ≤ ‖Chart.lift α 0 0‖ + 1 := by
    filter_upwards [A.cont.continuousAt.norm.eventually (gt_mem_nhds (lt_add_one ‖A.B 0‖)),
      A.regular.self_of_nhds.1.norm.eventually (gt_mem_nhds (lt_add_one ‖A.W 0‖)),
      A.smooth.continuous.continuousAt.norm.eventually (gt_mem_nhds (lt_add_one ‖A.Z 0‖)),
      (Chart.lift_smooth α).continuous.continuousAt.norm.eventually
        (gt_mem_nhds (lt_add_one ‖Chart.lift α (0:Parameter).1 (0:Parameter).2‖))]
      with q hb hw hz hl
    exact ⟨hb.le,hw.le,hz.le,hl.le⟩
  filter_upwards [eventually_small,eventually_parameter hs,eventually_parameter A.regular,
    eventually_parameter hb,eventually_parameter hC] with ε hε hs hr hb hc
  obtain ⟨ρ,hρ,hh⟩ := localize A hε
  obtain ⟨L,_,hL⟩ := project_force hε hα hα₁ hT A
  let r := min t (ρ/2)
  have hr' : 0 < r := lt_min ht (half_pos hρ)
  have he : ∀ᶠ p : ℝ × ℝ in 𝓝 0, ‖A.Z (ε,p)-A.Z (ε,0)‖ ≤ r := by
    have hu : Continuous (fun p : ℝ × ℝ => A.Z (ε,p)) :=
      A.smooth.continuous.comp (continuous_const.prodMk continuous_id)
    filter_upwards [(hu.tendsto 0).eventually (closedBall_mem_nhds _ hr')] with p hp
    exact (dist_eq_norm _ _).symm.trans_le hp
  obtain ⟨M,hM⟩ := (show ∀ᶠ M : ℝ in atTop, K ≤ M ∧ L ≤ M ∧ ‖A.B 0‖ + 1 ≤ M ∧
      ‖A.W 0‖ + 1 ≤ M ∧ ‖A.Z 0‖ + 1 ≤ M ∧ ‖Chart.lift α 0 0‖ + 1 + 1 ≤ M from
    (eventually_ge_atTop _).and ((eventually_ge_atTop _).and ((eventually_ge_atTop _).and
      ((eventually_ge_atTop _).and ((eventually_ge_atTop _).and
        (eventually_ge_atTop _)))))).exists
  obtain ⟨hm,hk,hb',hw',hz',hl'⟩ := hM
  have hx : ∀ᶠ p in 𝓝 (0:ℝ × ℝ), p.1 < R :=
    continuous_fst.continuousAt.eventually (gt_mem_nhds (by norm_num [R]))
  refine ⟨M,r,ρ,hK.trans hm,hr',by linarith [show r ≤ ρ/2 from min_le_right _ _],hh,?_⟩
  filter_upwards [hs,hr,hb,hc,he,hx,hL] with p hs hr hb hc he hx hL
  obtain ⟨hcont,hact,hsol⟩ := hr
  obtain ⟨hb,hw,hz,hl⟩ := hb
  refine ⟨hcont,hact,hsol,hs,(hc hε).mono hm (min_le_left _ _),
    hb.trans hb',hw.trans hw',hz.trans hz',(add_le_add_left hl _).trans hl',he,hx,?_⟩
  intro h F hF d S b hb
  exact (hL h F hF d S b hb hact hsol).trans (mul_le_mul_of_nonneg_right hk (sq_nonneg _))

end Orlicz.Counter.Time
