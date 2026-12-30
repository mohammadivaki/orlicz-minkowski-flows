import Orlicz.NormalizedHigherPolar
import Orlicz.NormalizedLipschitz

/-! # The Lipschitz parameter in the polar equation

The first variation yields a uniform Lipschitz constant for η. In the
interior of the interval the support equation at one fixed direction
also yields smoothness of η.
-/

noncomputable section

open Set Filter Topology MeasureTheory ConvexBody
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open ParabolicCurvature ParabolicCurvature.Analysis ParabolicCurvature.Evolution

namespace Orlicz.Nonlocal

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000

open Scalar Space
open Short (derivativesGroup derivativesSpace bilinearGroup bilinearSpace dualGroup dualSpace)
attribute [local instance] derivativesGroup derivativesSpace bilinearGroup bilinearSpace
  dualGroup dualSpace

variable {n : ℕ} {f : Profile n} {ϕ : ℝ → ℝ} {μ : Measure (Directions n)} {X : Path n}
    {P : Point n → ℝ} {T t : ℝ} {g : ℝ → Ambient n → ℝ}

theorem slice_smooth (hs : SmoothAlong g (Ico 0 T)) (ht : t ∈ Ico 0 T) (x : Directions n) :
    ContDiffAt ℝ ∞ (fun r => data (g r) x.val) t := by
  have hh := hs t ht x
  have hs' : ContDiffAt ℝ ∞ (fun r => Short.jet (g r) x.val) t :=
    (hh.prodMk ((smooth_dx hh).prodMk (smooth_dx (smooth_dx hh)))).comp
      (f := fun s => (s,x.val)) t (contDiffAt_id.prodMk contDiffAt_const)
  simp_rw [data_eq,delta]
  exact contDiffAt_const.add ((Analysis.lift x.val).contDiff.contDiffAt.comp t hs')

theorem smooth_parameter (E : Operator f ϕ P)
    (he : ∀ t ∈ X.D, ∀ u, HasDerivWithinAt (fun z => X.h z u) (X.v f ϕ t u) X.D t)
    (hD : Ico 0 T ⊆ X.D) (hg : ∀ r ∈ Ico 0 T, g r = (X.M r).K.innerSupportFun)
    (hs : SmoothAlong g (Ico 0 T)) (ht : t ∈ Ioo 0 T) : ContDiffAt ℝ ∞ X.η t := by
  obtain ⟨x⟩ := directions_nonempty n
  let F := fun r => 1 - (dt g r x.val - P (data (g r) x.val)) / g r x.val
  have hh (r : ℝ) (hr : r ∈ Ico 0 T) : g r x.val = X.h r x := by rw [hg r hr]; rfl
  have hF : ContDiffAt ℝ ∞ F t := by
    have ht' := Ioo_subset_Ico_self ht
    have hs' := hs t ht' x
    have h₁ : data (g t) x.val ∈ rootDomain n := by
      rw [hg t ht']
      exact (initial _).2 x
    have h₂ : g t x.val ≠ 0 := (hh t ht').trans_ne ((X.M t).pos x).ne'
    have hP := (E.smooth.contDiffAt ((rootDomain_open n).mem_nhds h₁)).comp t
      (slice_smooth hs ht' x)
    have hts : ContDiffAt ℝ ∞ (fun r => (r,x.val)) t := contDiffAt_id.prodMk contDiffAt_const
    have hu : ContDiffAt ℝ ∞ (fun r => g r x.val) t := hs'.comp (g := g.uncurry) (f := fun r => (r,x.val)) t hts
    have hd : ContDiffAt ℝ ∞ (fun r => dt g r x.val) t := (smooth_dt hs').comp (g := (dt g).uncurry) (f := fun r => (r,x.val)) t hts
    exact contDiffAt_const.sub ((hd.sub hP).div hu h₂)
  apply hF.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
  have hr' := Ioo_subset_Ico_self hr
  have hneigh := Ico_mem_nhds hr.1 hr.2
  have h₁ : HasDerivAt (fun s => g s x.val) (X.v f ϕ r x) r :=
    ((he r (hD hr') x).hasDerivAt (mem_of_superset hneigh hD)).congr_of_eventuallyEq
      (eventually_of_mem hneigh hh)
  have heq : dt g r x.val = X.v f ϕ r x :=
    (has_dt ((hs r hr' x).differentiableAt (by simp))).unique h₁
  unfold F
  rw [heq,hg r hr',Path.v,velocity_primal E,add_sub_cancel_left]
  change X.η r = 1 - (1-X.η r) * (X.M r).h x / (X.M r).h x
  rw [mul_div_cancel_right₀ _ ((X.M r).pos x).ne',sub_sub_cancel]

/-- Divide η by a common upper bound for its size and its Lipschitz constant. -/
theorem parameter [IsFiniteMeasure μ] (hn : 0 < n) (d : Datum f μ) (A : Speed ϕ)
    (E : Operator f ϕ P) (N : X.Normalized μ ϕ) (H : X.SmoothTime)
    (he : ∀ t ∈ X.D, ∀ u, HasDerivWithinAt (fun z => X.h z u) (X.v f ϕ t u) X.D t)
    (B : X.Controlled) (R : X.Regular) :
    ∃ (L : ℝ) (c : ℝ → ℝ),
      (∀ t, L*c t = X.η t) ∧ (∀ t ∈ X.D, c t ∈ Icc (0:ℝ) 1) ∧
      (∀ t ∈ X.D, 0 < t → DifferentiableAt ℝ c t ∧ |deriv c t| ≤ 1) ∧
      ∀ t ∈ X.D, ∀ s ∈ X.D, dist (c t) (c s) ≤ dist t s := by
  obtain ⟨K,hK,hl⟩ := lipschitz hn d A X N H he B R
  obtain ⟨a,b,ha,hb,h⟩ := B
  obtain ⟨x⟩ := directions_nonempty n
  let L := max K b
  let c := fun t => X.η t / L
  have hL : 0 < L := hK.trans_le (le_max_left _ _)
  have hcl (t) (ht : t ∈ X.D) (s) (hs : s ∈ X.D) : dist (c t) (c s) ≤ dist t s := by
    rw [Real.dist_eq,Real.dist_eq,← sub_div,abs_div,abs_of_pos hL,div_le_iff₀ hL,mul_comm]
    exact (hl t ht s hs).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
  refine ⟨L,c,fun _ => mul_div_cancel₀ _ hL.ne',?_,?_,hcl⟩
  · intro t ht
    obtain ⟨h₁,h₂⟩ := (h (⟨t,ht⟩,x)).2
    exact ⟨div_nonneg (ha.le.trans h₁) hL.le,(div_le_one hL).mpr (h₂.trans (le_max_right _ _))⟩
  intro t ht ht'
  obtain ⟨T,htT,hD,g,hg,hs⟩ := extension H ht
  have hdc : DifferentiableAt ℝ c t :=
    ((smooth_parameter E he hD hg hs (show t ∈ Ioo 0 T from ⟨ht',htT⟩)).differentiableAt
      (by simp)).div_const _
  have hLip : LipschitzOnWith 1 c X.D := LipschitzOnWith.of_dist_le_mul fun t ht s hs => by
    simpa using hcl t ht s hs
  have hn := mem_of_superset (Ico_mem_nhds ht' htT) hD
  exact ⟨hdc,by simpa only [Real.norm_eq_abs,NNReal.coe_one] using
    hdc.hasDerivAt.le_of_lipschitzOn hn hLip⟩

end Orlicz.Nonlocal
