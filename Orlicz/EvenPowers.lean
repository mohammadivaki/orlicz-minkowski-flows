import Orlicz.EvenFlow
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Remark 2.2

The estimates for the coordinate integrals follow from the volume of
a strip and the layer cake formula. We keep the factor 1/f in the
measure throughout. The bounds are uniform in the direction.
-/

noncomputable section
open Set Filter Topology MeasureTheory ConvexBody
open scoped ContDiff RealInnerProductSpace Pointwise
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace Orlicz

variable {n : ℕ} {μ : Measure (Directions n)} {f : Profile n} {p q : ℝ}

/-- The cone over the strip is contained in a rectangular box with
one side of length 2t and all other sides of length 2. -/
theorem strip_volume (v : Directions n) {t : ℝ} (ht : 0 ≤ t) :
    (area n).real (Polar.strip v t) ≤ ((n : ℝ)+1) * (2*t * 2^n) := by
  let e : Ambient n := EuclideanSpace.single 0 1
  let Φ : Ambient n ≃ₗᵢ[ℝ] Ambient n := (ℝ ∙ (v.val - e))ᗮ.reflection
  have he : Φ v.val = e := Submodule.reflection_sub (by simp [e])
  have hi (x : Ambient n) : Φ x 0 = ⟪v.val,x⟫ := by
    rw [← Φ.inner_map_map v.val x,he]
    simp [e]
  let Ψ : Ambient n → Fin (n+1) → ℝ := fun x => (Φ x).ofLp
  have hp : MeasurePreserving Ψ volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp _).comp Φ.measurePreserving
  let b := fun i : Fin (n+1) => if i = 0 then t else (1:ℝ)
  let A := Ioo (0:ℝ) 1 • (Subtype.val '' Polar.strip v t)
  have hs : A ⊆ Ψ ⁻¹' Icc (-b) b := by
    rintro _ ⟨r,⟨hr,hr'⟩,_,⟨u,hu,rfl⟩,rfl⟩
    have hc (i : Fin (n+1)) : -(b i) ≤ Ψ (r • u.val) i ∧ Ψ (r • u.val) i ≤ b i := by
      apply abs_le.mp
      by_cases h : i = 0
      · subst i
        simp only [b,ite_true,Ψ,hi,real_inner_smul_right,abs_mul,abs_of_pos hr]
        exact (mul_le_of_le_one_left (abs_nonneg _) hr'.le).trans hu
      · simp only [b,h,↓reduceIte,Ψ]
        exact (PiLp.norm_apply_le (Φ (r • u.val)) i).trans
          (by simpa only [Φ.norm_map,norm_smul,norm_dir,Real.norm_eq_abs,abs_of_pos hr,mul_one]
            using hr'.le)
    exact ⟨fun i => (hc i).1,fun i => (hc i).2⟩
  have hlu : -b ≤ b := by
    intro i
    have hb (j) : 0 ≤ b j := by by_cases h : j = 0 <;> simp [h,b,ht]
    exact neg_le_self (hb i)
  have hm := (measure_mono (μ:=volume) hs).trans_eq
    (hp.measure_preimage measurableSet_Icc.nullMeasurableSet)
  change (volume : Measure (Ambient n)).toSphere.real (Polar.strip v t) ≤ _
  rw [measureReal_def,Measure.toSphere_apply' _ (Polar.strip_measurable v t),
    finrank_euclideanSpace_fin,ENNReal.toReal_mul,ENNReal.toReal_natCast,Nat.cast_add,
    Nat.cast_one]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (ENNReal.toReal_mono isCompact_Icc.measure_ne_top hm).trans
  rw [Real.volume_Icc_pi_toReal hlu,Fin.prod_univ_succ]
  norm_num [b,sub_neg_eq_add,two_mul]

/-- The factor 1/f is bounded on the sphere. -/
theorem strip_measure [IsFiniteMeasure μ] (d : Datum f μ) :
    ∃ B : ℝ, 0 < B ∧ ∀ v t, 0 ≤ t → μ.real (Polar.strip v t) ≤ B*t := by
  let w (u : Directions n) := 1 / f u
  have hw : Continuous w := continuous_const.div f.continuous (fun u => (d.pos u).ne')
  obtain ⟨a,_,ha⟩ := isCompact_univ.exists_isMaxOn
    ⟨Classical.choice (directions_nonempty n),mem_univ _⟩ hw.continuousOn
  have hpos : 0 < w a := one_div_pos.mpr (d.pos _)
  refine ⟨w a * (((n:ℝ)+1)* (2*2^n)),by positivity,fun v t ht => ?_⟩
  let S := Polar.strip v t
  have hm := Polar.strip_measurable v t
  have he : μ.real S = ∫ u in S, w u ∂area n := by
    rw [← integral_indicator hm,← integral_indicator_one hm,d.integrate]
    apply integral_congr_ae
    filter_upwards with u
    by_cases h : u ∈ Polar.strip v t <;> simp [h,w]
  rw [he]
  refine (setIntegral_mono_on (cint hw).integrableOn (integrable_const (w a)).integrableOn hm
    (fun u _ => ha (mem_univ u))).trans ?_
  rw [setIntegral_const,smul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (strip_volume v ht) hpos.le).trans_eq (by ring)


variable [IsFiniteMeasure μ]

/-- Integrability of |⟨u,v⟩|ᵖ for −1 < p < 0. For a level t > 1, the
measure of the superlevel set is at most B t^(1/p), and 1/p < −1. -/
theorem segment_power (d : Datum f μ) (hp : -1 < p) (hp' : p < 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ v, Integrable (fun u => segment v u ^ p) μ ∧
      (∫ u, segment v u ^ p ∂μ) ≤ C := by
  obtain ⟨B,hB,h⟩ := strip_measure d
  let G (t : ℝ) := if t ≤ 1 then μ.real univ else B * t ^ p⁻¹
  have hp₁ : p⁻¹ < -1 := by
    rw [← one_div,div_lt_iff_of_neg hp']
    linarith
  have hG : IntegrableOn G (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi (show (0:ℝ) ≤ 1 from zero_le_one)]
    apply IntegrableOn.union
    · exact (integrableOn_const (C := μ.real univ) (measure_Ioc_lt_top).ne).congr_fun
        (fun _ hx => (ite_eq_left hx.2).symm) measurableSet_Ioc
    · exact IntegrableOn.congr_fun ((integrableOn_Ioi_rpow_of_lt hp₁ zero_lt_one).const_mul B)
        (fun _ hx => (ite_eq_right (not_le.mpr hx)).symm) measurableSet_Ioi
  refine ⟨max 1 (∫ t in Ioi 0, G t),by positivity,fun v => ?_⟩
  let F (u) := segment v u ^ p
  let g (t : ℝ) := μ.real {u | t < F u}
  have hg (t : ℝ) : g t ≤ G t := by
    unfold G
    split
    · exact measureReal_mono (subset_univ _)
    · next ht =>
      have ht₀ := zero_lt_one.trans (lt_of_not_ge ht)
      apply le_trans _ (h v (t ^ p⁻¹) (Real.rpow_nonneg ht₀.le _))
      refine measureReal_mono ?_
      intro u hu
      change segment v u ≤ t ^ p⁻¹
      by_contra! hle
      have hh := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos ht₀ p⁻¹) hle.le hp'.le
      rw [Real.rpow_inv_rpow ht₀.le hp'.ne] at hh
      exact (show t < F u from hu).not_ge hh
  have hgm : Measurable g := by
    apply Antitone.measurable
    intro s t hst
    exact measureReal_mono (fun _ hu => hst.trans_lt hu)
  have hgi : IntegrableOn g (Ioi 0) := by
    refine Integrable.mono' hG hgm.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (show 0 ≤ g t from measureReal_nonneg)]
    exact hg t
  have hfm : Measurable F := (segment v).continuous.measurable.pow_const _
  have hfp : 0 ≤ᵐ[μ] F := Eventually.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) _
  have hfi : Integrable F μ := by
    refine ⟨hfm.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hfp).mpr ?_⟩
    rw [lintegral_eq_lintegral_meas_lt μ hfp hfm.aemeasurable]
    apply lt_of_le_of_lt _ hgi.lintegral_lt_top
    apply lintegral_mono
    intro t
    exact (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm.le
  refine ⟨hfi,le_trans ?_ (le_max_right _ _)⟩
  rw [hfi.integral_eq_integral_meas_lt hfp]
  exact integral_mono hgi hG hg


/-- The logarithmic estimate follows from the power estimate with p = −1/2. -/
theorem segment_log (d : Datum f μ) :
    ∃ C : ℝ, 0 < C ∧ LowerIntegral μ Real.log C := by
  obtain ⟨B,hB,h⟩ := segment_power d (p := -1/2) (by norm_num) (by norm_num)
  refine ⟨2*B,by positivity,fun v => ?_⟩
  let G (u) := 2 * segment v u ^ ((-1:ℝ)/2)
  have hi : Integrable G μ := (h v).1.const_mul 2
  have hh : ∀ᵐ u ∂μ, |Real.log (segment v u)| ≤ G u := by
    filter_upwards [segment_ae d v] with u hu
    have hg := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu ((-1:ℝ)/2))
    rw [Real.log_rpow hu] at hg
    rw [abs_of_nonpos (Real.log_nonpos hu.le (segment_le v u))]
    unfold G
    linarith
  have hj : Integrable (fun u => Real.log (segment v u)) μ :=
    hi.mono' (segment v).continuous.measurable.log.aestronglyMeasurable hh
  refine ⟨hj,?_⟩
  have hb : (∫ u, -Real.log (segment v u) ∂μ) ≤ ∫ u, G u ∂μ :=
    integral_mono_ae hj.neg hi (hh.mono fun _ h' => (neg_le_abs _).trans h')
  unfold G at hb
  rw [integral_neg,integral_const_mul] at hb
  linarith [(h v).2]

def powerSpeed (p s : ℝ) := s ^ (1-p)

theorem speed_power (p : ℝ) : Speed (powerSpeed p) :=
  ⟨contDiffOn_id.rpow_const_of_ne fun _ ht => (show (0:ℝ) < _ from ht).ne',
    fun _ ht => Real.rpow_pos_of_pos ht _⟩

theorem inv_power {s : ℝ} (hs : 0 ≤ s) : 1 / powerSpeed p s = s ^ (p-1) := by
  rw [powerSpeed,one_div,← Real.rpow_neg hs,neg_sub]

theorem primitive_power (hp : 0 < p) {s : ℝ} (hs : 0 < s) :
    Approx.primitive (powerSpeed p) s = s ^ p / p := by
  have he : EqOn (fun t => 1 / powerSpeed p t) (fun t => t ^ (p-1)) (uIcc 0 s) := by
    rw [uIcc_of_le hs.le]
    exact fun _ ht => inv_power ht.1
  rw [Approx.primitive,intervalIntegral.integral_congr he,
    integral_rpow (.inl (by linarith)),sub_add_cancel,Real.zero_rpow hp.ne',sub_zero]

theorem fromOne_log {s : ℝ} (hs : 0 < s) :
    fromOne (powerSpeed 0) s = Real.log s := by
  have h : (0:ℝ) ∉ uIcc 1 s := fun h => (lt_min zero_lt_one hs).not_ge h.1
  simpa only [fromOne,powerSpeed,sub_zero,Real.rpow_one,div_one] using integral_one_div h

theorem finite_power (hp : p < 0) : TailFinite (powerSpeed p) := by
  intro s hs
  have h := integrableOn_Ioi_rpow_of_lt (by linarith : p-1 < -1) hs
  exact h.congr_fun (fun _ ht => (inv_power (hs.trans ht).le).symm) measurableSet_Ioi

theorem tail_power (hp : p < 0) {s : ℝ} (hs : 0 < s) :
    tailIntegral (powerSpeed p) s = s ^ p / (-p) := by
  have he : EqOn (fun t => 1 / powerSpeed p t) (fun t => t ^ (p-1)) (Ioi s) :=
    fun _ ht => inv_power (hs.trans ht).le
  rw [tailIntegral,setIntegral_congr_fun measurableSet_Ioi he,
    integral_Ioi_rpow_of_lt (by linarith) hs,sub_add_cancel,neg_div,div_neg]


omit [IsFiniteMeasure μ] in
/-- Remark 2.2 (1), case (3-a). -/
theorem remark_2_2_a (hp : 0 < p) (M : Surface n) : EvenHypotheses μ (powerSpeed p) M := by
  apply EvenHypotheses.a
  · intro s hs
    apply (intervalIntegral.intervalIntegrable_rpow' (a:=0) (b:=s) (by linarith : -1 < p-1)).congr_uIoo
    rw [uIoo_of_lt hs]
    exact fun _ ht => (inv_power ht.1.le).symm
  · apply ((tendsto_rpow_atTop hp).atTop_div_const hp).congr'
    filter_upwards [eventually_gt_atTop 0] with s hs using (primitive_power hp hs).symm

/-- Remark 2.2 (1), case (3-b). -/
theorem remark_2_2_b (d : Datum f μ) (M : Surface n) : EvenHypotheses μ (powerSpeed 0) M := by
  apply EvenHypotheses.b
  · apply Real.tendsto_log_atTop.congr'
    filter_upwards [eventually_gt_atTop 0] with s hs using (fromOne_log hs).symm
  obtain ⟨C,hC,h⟩ := segment_log d
  refine ⟨C,hC,fun v => ?_⟩
  have he : (fun u => fromOne (powerSpeed 0) (segment v u)) =ᵐ[μ]
      fun u => Real.log (segment v u) := by
    filter_upwards [segment_ae d v] with u hu using fromOne_log hu
  exact ⟨(h v).1.congr he.symm,(h v).2.trans_eq (integral_congr_ae he).symm⟩

omit [IsFiniteMeasure μ] in
/-- Remark 2.2 (1), case (3-c). -/
theorem remark_2_2_c (hp : -(n:ℝ)-1 < p) (hp' : p < 0) (M : Surface n) :
    EvenHypotheses μ (powerSpeed p) M := by
  refine EvenHypotheses.c (finite_power hp') ⟨p,hp,hp',1 / (-p),eventually_map.mpr ?_⟩
  filter_upwards [eventually_mem_nhdsWithin] with s hs
  rw [tail_power hp' hs,div_right_comm,div_self (Real.rpow_pos_of_pos hs p).ne']

/-- Remark 2.2 (1), case (3-d). The bound on the segment integrals is
independent of the choice of initial hypersurface. -/
theorem power_condition_d (d : Datum f μ) (hp : -1 < p) (hp' : p < 0) :
    TailFinite (powerSpeed p) ∧ Tendsto (tailIntegral (powerSpeed p)) (𝓝[>] 0) atTop ∧
    ∃ C : ℝ, 0 < C ∧ UpperIntegral μ (tailIntegral (powerSpeed p)) C := by
  have h₀ := neg_pos.mpr hp'
  refine ⟨finite_power hp',?_,?_⟩
  · apply ((tendsto_rpow_neg_nhdsGT_zero hp').atTop_div_const h₀).congr'
    filter_upwards [eventually_mem_nhdsWithin] with s hs using (tail_power hp' hs).symm
  obtain ⟨B,hB,h⟩ := segment_power d hp hp'
  refine ⟨B / (-p),div_pos hB h₀,fun v => ?_⟩
  have he : (fun u => tailIntegral (powerSpeed p) (segment v u)) =ᵐ[μ]
      fun u => segment v u ^ p / (-p) := by
    filter_upwards [segment_ae d v] with u hu using tail_power hp' hu
  refine ⟨((h v).1.div_const _).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_div]
  exact div_le_div_of_nonneg_right (h v).2 h₀.le


/-- Spheres of arbitrary positive radius as admissible initial surfaces. -/
theorem round_surface (n : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ M : Surface n, ∀ u, M.h u = r := by
  let K := r • closedUnitBall (Ambient n)
  have he (x : Ambient n) : K.innerSupportFun x = r * ‖x‖ := by
    unfold K
    rw [innerSupportFun_smul hr.le,innerSupportFun_closedUnitBall]
  have hs (u : Directions n) : supp K u = r := by
    change K.innerSupportFun u.val = r
    rw [he,norm_dir,mul_one]
  refine ⟨⟨K,?_,?_,fun u => hr.trans_eq (hs u).symm,fun _ _ => r,?_,
    ContinuousMap.const _ (r ^ n),?_⟩,hs⟩
  · change (0 : Ambient n) ∈ interior (r • Metric.closedBall (0 : Ambient n) 1)
    rw [smul_closedBall' hr.ne',smul_zero,mul_one,Real.norm_eq_abs,abs_of_pos hr]
    exact interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball (Metric.mem_ball_self hr)
  · rw [show K.innerSupportFun = fun x => r * ‖x‖ from funext he]
    exact fun _ hx => (contDiffAt_const.mul (contDiffAt_norm ℝ hx)).contDiffWithinAt
  · intro u
    rw [show ⇑(supp K) = fun _ => r from funext hs]
    exact principal_constant u hr
  · intro u
    simp [pk_const]

/-- In case (3-d), divergence of the tail at zero allows one to choose
an initial sphere with entropy greater than the prescribed bound. -/
theorem case_d_initial (d : Datum f μ) {ϕ : ℝ → ℝ} (hi : TailFinite ϕ)
    (ht : Tendsto (tailIntegral ϕ) (𝓝[>] 0) atTop) {C : ℝ} (hc : 0 < C)
    (hb : UpperIntegral μ (tailIntegral ϕ) C) :
    ∃ M : Surface n, OriginSymmetric M.K ∧ C < entropy μ (tailIntegral ϕ) M ∧
      EvenHypotheses μ ϕ M := by
  let _ := d.openPos
  let _ := directions_nonempty n
  have hm : 0 < μ.real univ :=
    ENNReal.toReal_pos (isOpen_univ.measure_pos μ univ_nonempty).ne' (measure_ne_top μ _)
  obtain ⟨r,hr,hg⟩ := (eventually_mem_nhdsWithin.and
    (ht.eventually (eventually_gt_atTop (C / μ.real univ)))).exists
  obtain ⟨M,hM⟩ := round_surface n hr
  have he : C < entropy μ (tailIntegral ϕ) M := by
    simpa only [entropy,hM,integral_const,smul_eq_mul] using (div_lt_iff₀' hm).mp hg
  exact ⟨M,fun _ => (hM _).trans (hM _).symm,he,.d hi ht ⟨C,hc,hb,he⟩⟩

theorem remark_2_2_d (d : Datum f μ) (hp : -1 < p) (hp' : p < 0) :
    ∃ M : Surface n, OriginSymmetric M.K ∧ EvenHypotheses μ (powerSpeed p) M := by
  obtain ⟨hi,ht,_,hc,hb⟩ := power_condition_d d hp hp'
  obtain ⟨M,hs,_,h⟩ := case_d_initial d hi ht hc hb
  exact ⟨M,hs,h⟩

/-- Remark 2.2 (2). In case (3-a) the segment integral is finite,
with a bound independent of the direction. -/
theorem remark_2_2_integral {ϕ : ℝ → ℝ} (A : Approx.Law ϕ) :
    UpperIntegral μ (Approx.primitive ϕ) (μ.real univ * Approx.primitive ϕ 1) := by
  intro v
  have hi : Integrable (fun u => Approx.primitive ϕ (segment v u)) μ :=
    cint (A.cont_primitive.comp_continuous (segment v).continuous fun u => show 0 ≤ segment v u from abs_nonneg _)
  refine ⟨hi,?_⟩
  simpa only [integral_const,smul_eq_mul] using
    integral_mono hi (integrable_const (Approx.primitive ϕ 1)) (fun u =>
      A.mono (show 0 ≤ segment v u from abs_nonneg _) (mem_Ici.mpr zero_le_one) (segment_le v u))

end Orlicz
