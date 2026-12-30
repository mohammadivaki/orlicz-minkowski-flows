import Orlicz.Compactness
noncomputable section
open Set Filter Topology MeasureTheory ConvexBody
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
namespace Orlicz
variable {n : ℕ}
variable {ϕ Φ : ℝ → ℝ} {μ : Measure (Directions n)} {f : Profile n}


theorem segment_cont : Continuous (segment (n := n)) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : Directions n × Directions n => |⟪p.1.val,p.2.val⟫|)
  fun_prop

theorem segment_le (v u : Directions n) : segment v u ≤ 1 := by
  change |⟪v.val,u.val⟫| ≤ 1
  simpa only [norm_dir,one_mul] using abs_real_inner_le_norm v.val u.val

theorem segment_ae (d : Datum f μ) (v : Directions n) : ∀ᵐ u ∂μ, 0 < segment v u := by
  rw [d.density]
  rw [ae_iff]
  apply withDensity_absolutelyContinuous
  have hm : MeasurableSet {u | ¬ (0 < segment v u)} :=
    (isOpen_lt (continuous_const (y := (0:ℝ))) (segment v).continuous).measurableSet.compl
  rw [Measure.toSphere_apply' _ hm]
  let S := (ℝ ∙ v.val)ᗮ
  have hs : S ≠ ⊤ := by
    intro he
    have hv : v.val ∈ S := he.symm ▸ Submodule.mem_top
    have h := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hv
    simp at h
  have hzero := Measure.addHaar_submodule volume S hs
  apply mul_eq_zero_of_right
  apply measure_mono_null _ hzero
  rintro _ ⟨r,_,_,⟨u,hu,rfl⟩,rfl⟩
  apply S.smul_mem
  apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
  simpa [segment] using (show ¬ 0 < segment v u from hu)

def cap (v : Directions n) : Profile n :=
  ⟨fun u => max (segment v u - 1/2) 0, by fun_prop⟩

theorem cap_pos [IsFiniteMeasure μ] (d : Datum f μ) :
    ∃ c : ℝ, 0 < c ∧ ∀ v, c ≤ ∫ u, cap v u ∂μ := by
  let _ := d.openPos
  have hc : Continuous (cap (n := n)) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact ((continuous_eval.comp ((segment_cont.comp continuous_fst).prodMk continuous_snd)).sub
      continuous_const).max continuous_const
  obtain ⟨v,_,hv⟩ := isCompact_univ.exists_isMinOn
    ⟨Classical.choice (directions_nonempty n),mem_univ _⟩ ((Approx.integral_cont μ).comp hc).continuousOn
  refine ⟨_,?_,fun u => hv (mem_univ u)⟩
  apply (cap v).continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (x := v) (HasCompactSupport.of_compactSpace _) (fun _ => le_max_right _ _)
  norm_num [cap,segment,real_inner_self_eq_norm_sq,norm_dir]

def LowerIntegral (μ : Measure (Directions n)) (Φ : ℝ → ℝ) (C : ℝ) :=
  ∀ v, Integrable (fun u => Φ (segment v u)) μ ∧ -C ≤ ∫ u, Φ (segment v u) ∂μ
def UpperIntegral (μ : Measure (Directions n)) (Φ : ℝ → ℝ) (C : ℝ) :=
  ∀ v, Integrable (fun u => Φ (segment v u)) μ ∧ (∫ u, Φ (segment v u) ∂μ) ≤ C

variable [IsFiniteMeasure μ]

/-- Integrate over the two caps and their complement. In case (3-b) the
nonpositive integral of Φ on the caps may be added to the lower bound. -/
theorem cap_estimate (d : Datum f μ) (hc : ContinuousOn Φ (Ioi 0))
    (hm : MonotoneOn Φ (Ioi 0)) {C : ℝ}
    (hcase : (C = 0 ∧ ∀ t, 0 < t → 0 ≤ Φ t) ∨ (Φ 1 = 0 ∧ LowerIntegral μ Φ C))
    (M : Surface n) (hs : OriginSymmetric M.K) {x : Ambient n} (hx : x ∈ M.K)
    (hr : 2 < ‖x‖) (h0 : x ≠ 0) :
    Φ (‖x‖/2) * (∫ u, cap (dir x h0) u ∂μ) ≤ entropy μ Φ M + C := by
  let v := dir x h0
  let F := Φ (‖x‖/2)
  have he : Integrable (fun u => Φ (M.h u)) μ :=
    cint (hc.comp_continuous M.h.continuous fun u => M.pos u)
  have hg (u) (hu : 1/2 < segment v u) (hp : 0 ≤ F) :
      F * cap v u ≤ Φ (M.h u) := by
    have ht : segment v u - 1/2 ≤ 1 := by linarith [segment_le v u]
    apply le_trans (mul_le_of_le_one_right hp (show cap v u ≤ 1 from max_le ht zero_le_one))
    apply hm (by change 0 < ‖x‖/2; linarith) (M.pos u)
    exact le_trans (by nlinarith : ‖x‖/2 ≤ ‖x‖ * segment v u) (support_diameter hs hx h0 u)
  have hg' (u) (hu : segment v u ≤ 1/2) : cap v u = 0 :=
    max_eq_right (sub_nonpos.mpr hu)
  have hi : Integrable (fun u => F * cap v u) μ :=
    (cint (cap v).continuous).const_mul F
  rw [← integral_const_mul]
  rcases hcase with ⟨rfl,hp⟩|⟨h₁,hb⟩
  · rw [add_zero]
    apply integral_mono hi he
    intro u
    rcases lt_or_ge (1/2) (segment v u) with hu|hu
    · exact hg u hu (hp _ (by linarith))
    · simpa only [hg' u hu,mul_zero] using hp _ (M.pos u)
  · have hp : 0 ≤ F := h₁.ge.trans (hm (show 0 < (1:ℝ) by norm_num)
      (show 0 < ‖x‖/2 by linarith) (by linarith))
    have hj : (∫ u, F * cap v u + Φ (segment v u) ∂μ) ≤ entropy μ Φ M := by
      apply integral_mono_ae (hi.add (hb v).1) he
      filter_upwards [segment_ae d v] with u hu
      change F * cap v u + Φ (segment v u) ≤ Φ (M.h u)
      rcases lt_or_ge (1/2) (segment v u) with h|h
      · exact (add_le_of_nonpos_right ((hm hu (mem_Ioi.mpr zero_lt_one) (segment_le v u)).trans_eq h₁)).trans
          (hg u h hp)
      · simp only [hg' u h,mul_zero,zero_add]
        exact hm hu (M.pos u) ((le_mul_of_one_le_left hu.le (by linarith : 1 ≤ ‖x‖)).trans
          (support_diameter hs hx h0 u))
    rw [integral_add hi (hb v).1] at hj
    change (∫ u, F * cap v u ∂μ) ≤ _
    linarith only [hj,(hb v).2]

theorem cases_ab (d : Datum f μ) (hc : ContinuousOn Φ (Ioi 0))
    (hm : MonotoneOn Φ (Ioi 0)) {C : ℝ}
    (hcase : (C = 0 ∧ ∀ t, 0 < t → 0 ≤ Φ t) ∨ (Φ 1 = 0 ∧ LowerIntegral μ Φ C))
    (ht : Tendsto Φ atTop atTop) (E : ℝ) :
    ∃ b : ℝ, 0 < b ∧ ∀ M : Surface n, OriginSymmetric M.K → entropy μ Φ M = E →
      ∀ u, M.h u ≤ b := by
  obtain ⟨c,hc',hv⟩ := cap_pos d
  obtain ⟨R,hR⟩ := eventually_atTop.1 (ht.eventually (eventually_gt_atTop (max 0 ((E+C)/c))))
  refine ⟨max 2 (2*R),by positivity,fun M hs he => supp_le_of_norm ?_⟩
  intro x hx
  by_contra! h
  obtain ⟨hr,hr'⟩ := max_lt_iff.mp h
  have h0 := norm_pos_iff.mp (by linarith : 0 < ‖x‖)
  have hg := max_lt_iff.mp (hR (‖x‖/2) (by linarith))
  have hi := cap_estimate d hc hm hcase M hs hx hr h0
  rw [he] at hi
  exact ((div_lt_iff₀ hc').mp hg.2).not_ge
    ((mul_le_mul_of_nonneg_left (hv _) hg.1.le).trans hi)
theorem case_d (d : Datum f μ) (hc : ContinuousOn Φ (Ioi 0))
    (hm : AntitoneOn Φ (Ioi 0)) (hp : ∀ t, 0 < t → 0 < Φ t)
    (ht : Tendsto Φ atTop (𝓝 0)) {C E : ℝ} (hi : UpperIntegral μ Φ C) (hg : C < E) :
    ∃ b : ℝ, 0 < b ∧ ∀ M : Surface n, OriginSymmetric M.K → entropy μ Φ M = E →
      ∀ u, M.h u ≤ b := by
  have hh : Tendsto (fun s => μ.real univ * Φ s + C) atTop (𝓝 C) := by
    simpa using ((tendsto_const_nhds (x := μ.real univ)).mul ht).add_const C
  obtain ⟨R,hR⟩ := eventually_atTop.1 (hh.eventually (gt_mem_nhds hg))
  refine ⟨max 1 (2*R),by positivity,fun M hs he => supp_le_of_norm ?_⟩
  intro x hx
  by_contra! h
  obtain ⟨hr,hr'⟩ := max_lt_iff.mp h
  have h0 := norm_pos_iff.mp (by linarith : 0 < ‖x‖)
  let v := dir x h0
  have hj : entropy μ Φ M ≤ ∫ u, Φ (‖x‖/2) + Φ (segment v u) ∂μ := by
    apply integral_mono_ae (cint (hc.comp_continuous M.h.continuous fun u => M.pos u))
      ((integrable_const _).add (hi v).1)
    filter_upwards [segment_ae d v] with u hu
    change Φ (M.h u) ≤ Φ (‖x‖/2) + Φ (segment v u)
    have hpos : 0 < ‖x‖/2 := by linarith
    rcases lt_or_ge (1/2) (segment v u) with hcap|_
    · exact (hm hpos (M.pos u) ((show ‖x‖/2 ≤ ‖x‖ * segment v u by nlinarith).trans
        (support_diameter hs hx h0 u))).trans (le_add_of_nonneg_right (hp _ hu).le)
    · exact (hm hu (M.pos u) ((le_mul_of_one_le_left hu.le hr.le).trans
        (support_diameter hs hx h0 u))).trans (le_add_of_nonneg_left (hp _ hpos).le)
  rw [he,integral_add (integrable_const _) (hi v).1,integral_const,smul_eq_mul] at hj
  exact (hR (‖x‖/2) (by linarith)).not_ge (hj.trans (add_le_add le_rfl (hi v).2))

end Orlicz
