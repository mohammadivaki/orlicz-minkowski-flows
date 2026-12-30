import Orlicz.FirstVariation
import Orlicz.Compactness
noncomputable section
open Set Filter Topology MeasureTheory ConvexBody
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
namespace Orlicz
variable {n : ℕ}
variable {ϕ Φ : ℝ → ℝ} {μ : Measure (Directions n)} {f : Profile n}

namespace Nonlocal
variable {M : Surface n} {Y Z : ℝ → Surface n} {T U a : ℝ}


variable {X : Path n} [IsFiniteMeasure μ]

theorem speed_bound (P : Speed ϕ) (f : Profile n) (B : X.Controlled) (R : X.Regular) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ X.D, ∀ u, |X.v f ϕ t u| ≤ C := by
  obtain ⟨a,b,ha,hb,h⟩ := B
  obtain ⟨c,D,_,hD,r⟩ := R
  obtain ⟨x⟩ := directions_nonempty n
  have hh := (h (⟨0,X.start⟩,x)).1
  obtain ⟨_,L,_,hL,hl⟩ := bounds_of_compact ha (hh.1.trans hh.2) P.smooth.continuousOn P.pos
  refine ⟨‖f‖ * b * L * D + b * b,by positivity,?_⟩
  intro t ht u
  obtain ⟨hx,hη⟩ := h (⟨t,ht⟩,u)
  have he : |X.η t| ≤ b := (abs_of_pos (ha.trans_le hη.1)).trans_le hη.2
  have hw : |X.h t u| ≤ b := (abs_of_pos ((X.M t).pos u)).trans_le hx.2
  have hs : |(X.M t).σ u| ≤ D :=
    (abs_of_pos ((X.M t).sigma_pos u)).trans_le (r (⟨t,ht⟩,u)).1.2
  have hp : |ϕ (X.h t u)| ≤ L :=
    (abs_of_pos (P.pos _ ((X.M t).pos u))).trans_le (hl _ hx).2
  apply (abs_sub _ _).trans
  simp only [abs_mul]
  have hf : |f u| ≤ ‖f‖ := f.norm_coe_le_norm _
  exact add_le_add (mul_le_mul (mul_le_mul (mul_le_mul hf hw (abs_nonneg _) (norm_nonneg _))
    hp (abs_nonneg _) (by positivity)) hs (abs_nonneg _) (by positivity))
    (mul_le_mul he hw (abs_nonneg _) hb.le)

theorem volume_lip (hn : 0 < n) (d : Datum f μ) (H : X.SmoothTime)
    (he : ∀ t ∈ X.D, ∀ u, HasDerivWithinAt (fun z => X.h z u) (X.v f ϕ t u) X.D t)
    (R : X.Regular) {C : ℝ} (hc : 0 < C) (hv : ∀ t ∈ X.D, ∀ u, |X.v f ϕ t u| ≤ C) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ X.D, ∀ r ∈ X.D, |X.V t - X.V r| ≤ L * |t-r| := by
  obtain ⟨_,D,_,hD,h⟩ := R
  have hb (t) (ht : t ∈ X.D) : ‖variation μ f (X.M t) (X.v f ϕ t)‖ ≤
      ‖f‖ * D * C * μ.real univ := by
    refine norm_integral_le_of_norm_le_const (Eventually.of_forall fun u => ?_)
    have hs : |(X.M t).σ u| ≤ D :=
      (abs_of_pos ((X.M t).sigma_pos u)).trans_le (h (⟨t,ht⟩,u)).1.2
    simp only [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul (mul_le_mul (f.norm_coe_le_norm u) hs (abs_nonneg _) (norm_nonneg _))
      (hv t ht u) (abs_nonneg _) (by positivity)
  refine ⟨‖f‖ * D * C * μ.real univ,by positivity,fun _ ht _ hr => ?_⟩
  exact X.interval.norm_image_sub_le_of_norm_hasDerivWithin_le
    (volume_derivative hn d H he) hb hr ht

theorem moment_lip (d : Datum f μ) (P : Speed ϕ) (B : X.Controlled)
    (he : ∀ t ∈ X.D, ∀ u, HasDerivWithinAt (fun z => X.h z u) (X.v f ϕ t u) X.D t)
    {C : ℝ} (hc : 0 < C) (hv : ∀ t ∈ X.D, ∀ u, |X.v f ϕ t u| ≤ C) :
    ∃ l L : ℝ, 0 < l ∧ 0 ≤ L ∧ (∀ t ∈ X.D, l ≤ moment μ ϕ (X.M t)) ∧
      ∀ t ∈ X.D, ∀ r ∈ X.D, |moment μ ϕ (X.M t) - moment μ ϕ (X.M r)| ≤ L * |t-r| := by
  obtain ⟨a,b,ha,hb,h⟩ := B
  obtain ⟨x⟩ := directions_nonempty n
  have hh (t) (ht : t ∈ X.D) (u) : X.h t u ∈ Icc a b := (h (⟨t,ht⟩,u)).1
  obtain ⟨l,_,hl,_,hℓ⟩ := bounds_of_compact ha ((hh 0 X.start x).1.trans (hh 0 X.start x).2)
    (g := fun z => z / ϕ z)
    (continuousOn_id.div P.smooth.continuousOn (fun z hz => (P.pos _ hz).ne'))
    (fun z hz => div_pos hz (P.pos _ hz))
  have hs : LocallyLipschitzOn (Icc a b) (fun z => z / ϕ z) := by
    intro z hz
    have hp := ha.trans_le hz.1
    have hd : ContDiffAt ℝ 1 (fun z => z / ϕ z) z :=
      contDiffAt_id.div ((P.smooth.contDiffAt (Ioi_mem_nhds hp)).of_le (by simp))
        (P.pos _ hp).ne'
    obtain ⟨K,U,hU,hK⟩ := hd.exists_lipschitzOnWith
    exact ⟨K,U,mem_nhdsWithin_of_mem_nhds hU,hK⟩
  obtain ⟨L,hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact isCompact_Icc hs
  let _ := d.openPos
  have hμ : 0 < μ.real univ :=
    ENNReal.toReal_pos (isOpen_univ.measure_pos μ ⟨x,mem_univ _⟩).ne' (measure_ne_top μ _)
  have hi (t) : Integrable (fun u => X.h t u / ϕ (X.h t u)) μ :=
    cint ((X.h t).continuous.div (P.comp (X.M t)) (fun u => (P.pos _ ((X.M t).pos u)).ne'))
  refine ⟨μ.real univ*l,L*C*μ.real univ,mul_pos hμ hl,by positivity,?_,?_⟩
  · intro t ht
    simpa only [moment,Path.h,integral_const,smul_eq_mul] using
      integral_mono (integrable_const l) (hi t) (fun u => (hℓ _ (hh t ht u)).1)
  intro t ht r hr
  unfold moment
  rw [← integral_sub (hi t) (hi r),← Real.norm_eq_abs,
    show (L:ℝ)*C*μ.real univ*|t-r| = L*(C*|t-r|)*μ.real univ by ring]
  refine norm_integral_le_of_norm_le_const (Eventually.of_forall fun u => ?_)
  have ha := hL.dist_le_mul _ (hh t ht u) _ (hh r hr u)
  rw [Real.dist_eq,Real.dist_eq] at ha
  exact ha.trans (mul_le_mul_of_nonneg_left
    (X.interval.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z hz => he z hz u) (fun z hz => hv z hz u) hr ht) (by positivity))

/-- The nonlocal coefficient is Lipschitz in time. We estimate the
numerator by the first variation and the denominator by the support
equation and the derivative of the function s ↦ s/ϕ(s). -/
theorem lipschitz (hn : 0 < n) (d : Datum f μ) (P : Speed ϕ) (X : Path n)
    (N : X.Normalized μ ϕ) (H : X.SmoothTime)
    (he : ∀ t ∈ X.D, ∀ u, HasDerivWithinAt (fun z => X.h z u) (X.v f ϕ t u) X.D t)
    (B : X.Controlled) (R : X.Regular) :
    ∃ L : ℝ, 0 < L ∧ ∀ t ∈ X.D, ∀ r ∈ X.D, |X.η t - X.η r| ≤ L * |t-r| := by
  obtain ⟨C,hC,hv⟩ := speed_bound P f B R
  obtain ⟨V,hV,hu⟩ := volume_lip hn d H he R hC hv
  obtain ⟨l,L,hl,hL,hw,hm⟩ := moment_lip d P B he hC hv
  obtain ⟨a,b,ha,hb,h⟩ := B
  obtain ⟨u⟩ := directions_nonempty n
  let m := fun t => moment μ ϕ (X.M t)
  have e (t) (ht : t ∈ X.D) : X.η t * m t = ((n:ℝ)+1) * X.V t := by
    rw [N t ht,zeta]
    exact div_mul_cancel₀ _ (hl.trans_le (hw _ ht)).ne'
  let K := ((n:ℝ)+1)*V + b*L
  have hk : 0 ≤ K := by unfold K; positivity
  refine ⟨(K+1)/l,by positivity,?_⟩
  intro t ht r hr
  have hη : |X.η r| ≤ b := (abs_of_pos (ha.trans_le (h (⟨r,hr⟩,u)).2.1)).trans_le
    (h (⟨r,hr⟩,u)).2.2
  rw [div_mul_eq_mul_div,le_div_iff₀ hl]
  calc
    _ ≤ |X.η t - X.η r| * m t := mul_le_mul_of_nonneg_left (hw _ ht) (abs_nonneg _)
    _ = |((n:ℝ)+1) * (X.V t - X.V r) - X.η r * (m t - m r)| := by
      conv => lhs; rhs; rw [← abs_of_pos (show 0 < m t from hl.trans_le (hw _ ht))]
      rw [← abs_mul,sub_mul,e _ ht,mul_sub ((n:ℝ)+1),← e _ hr]
      congr 1
      ring
    _ ≤ K * |t-r| := by
      apply (abs_sub _ _).trans
      rw [abs_mul,abs_mul,abs_of_pos (by positivity : 0 < (n:ℝ)+1)]
      unfold K
      rw [add_mul _ (b*L),mul_assoc ((n:ℝ)+1) V,mul_assoc b L]
      exact add_le_add (mul_le_mul_of_nonneg_left (hu t ht r hr) (by positivity))
        (mul_le_mul hη (hm t ht r hr) (abs_nonneg _) hb.le)
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)

end Nonlocal
end Orlicz
