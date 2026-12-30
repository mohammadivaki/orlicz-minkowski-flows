import Orlicz.Area
import ChristoffelMinkowski.SphereRotations
import PaperLib.Geometry.Convex.SmoothBody
import PaperLib.Geometry.Convex.DualCurvature.Basic
import PaperLib.Geometry.Convex.PolarSection
import PaperLib.Geometry.Convex.RadialArea

/-! # Lemma 3.3, case (3-c)

We follow [4, Lemmas 4.2 and 4.3] (Bianchi, Böröczky and Colesanti,
https://arxiv.org/pdf/1812.05213#page=5), with ambient dimension n+1.
Only a dimension-dependent bound for the volume product is needed in (6)
of [4]. The Auerbach basis argument and the spherical integration formula
below are adapted from UnifiedFlow.BoundsPolar. The proof of the nullity
of an equator is adapted from UnifiedFlow.BoundsDiameter.
-/

noncomputable section
open Set Filter Topology MeasureTheory Metric Module
open scoped RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace Orlicz
namespace Polar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

omit [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] in
private theorem norm_bound {x : E} (e : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E)
    (h : ∀ i, |⟪e i,x⟫| ≤ 1) : ‖x‖ ≤ (finrank ℝ E : ℝ) := by
  calc
    ‖x‖ = ‖∑ i, e.repr x i • e i‖ := by rw [e.sum_repr]
    _ ≤ ∑ i, ‖e.repr x i • e i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin (finrank ℝ E), (1 : ℝ) := Finset.sum_le_sum fun i _ => by
      simpa only [norm_smul,e.norm_eq_one,Real.norm_eq_abs,e.repr_apply_apply,mul_one] using h i
    _ = _ := by simp

private theorem image_bound (A : E →ₗ[ℝ] E) (K : ConvexBody E)
    (h : ∀ x ∈ K, ‖A x‖ ≤ (finrank ℝ E : ℝ)) :
    |A.det| * volume.real (K : Set E) ≤
      volume.real (closedBall (0 : E) (finrank ℝ E : ℝ)) := by
  have hs : A '' (K : Set E) ⊆ closedBall (0 : E) (finrank ℝ E : ℝ) := by
    rintro _ ⟨x,hx,rfl⟩
    rw [mem_closedBall,dist_zero_right]
    exact h x hx
  have hle := measureReal_mono (μ := volume) hs (isCompact_closedBall _ _).measure_lt_top.ne
  rwa [measureReal_def, Measure.addHaar_image_linearMap, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _)] at hle

/-- A dimension-dependent upper bound for the volume product suffices in the
diameter estimate. Use dual coordinates of an Auerbach basis for the body and
its polar. -/
theorem volume_product (K : ConvexBody E) (hK : (0 : E) ∈ interior (K : Set E))
    (hs : K.IsOriginSymmetric) :
    volume.real (K : Set E) * volume.real (K.polarBody hK : Set E) ≤
      volume.real (closedBall (0 : E) (finrank ℝ E : ℝ)) ^ 2 := by
  classical
  obtain ⟨b,f,hb,hf,hdual,_⟩ := K.exists_auerbach_basis hs hK
  let e := stdOrthonormalBasis ℝ E
  let A := b.equiv e.toBasis (Equiv.refl _)
  let B : E →ₗ[ℝ] E := A.symm
  have he (i) : A (b i) = e i := b.equiv_apply i e.toBasis (Equiv.refl _)
  have hc (i) (x : E) : ⟪e i,A x⟫ = f i x := by
    have hu : (innerₗ E (e i)).comp A.toLinearMap = (f i).toLinearMap := by
      apply b.ext
      intro j
      change ⟪e i,A (b j)⟫ = f i (b j)
      rw [he,hdual]
      split
      · subst j
        rw [real_inner_self_eq_norm_sq,e.norm_eq_one,one_pow]
      · exact e.inner_eq_zero ‹_›
    exact LinearMap.congr_fun hu x
  have h₁ := image_bound A.toLinearMap K (fun x hx =>
    norm_bound e (fun i => (hc i x).symm ▸ hf i x hx))
  have h₂ := image_bound (LinearMap.adjoint B) (K.polarBody hK) (by
    intro x hx
    apply norm_bound e
    intro i
    have him : B (e i) = b i := by rw [← he]; exact A.symm_apply_apply _
    rw [LinearMap.adjoint_inner_right,him]
    have hi : b i ∈ K := by
      have hh := (gauge_le_one_iff_mem_closure K.convex
        (mem_interior_iff_mem_nhds.mp hK)).mp (hb i).le
      rwa [K.isCompact.isClosed.closure_eq] at hh
    have hm := ConvexBody.mem_polarBody.mp hx
    have hl := hm _ (hs.neg_mem hi)
    rw [inner_neg_left] at hl
    exact abs_le.mpr ⟨neg_le.mp hl,hm _ hi⟩)
  have hdet : (LinearMap.adjoint B).det = B.det := by
    rw [← LinearMap.det_toMatrix e.toBasis, LinearMap.toMatrix_adjoint,
      Matrix.det_conjTranspose,LinearMap.det_toMatrix,star_trivial]
  rw [hdet] at h₂
  have hdet' : A.toLinearMap.det * B.det = 1 := by
    rw [← LinearMap.det_comp, show A.toLinearMap.comp B = LinearMap.id by
      ext x; exact A.apply_symm_apply x,LinearMap.det_id]
  have h := mul_le_mul h₁ h₂ (by positivity) measureReal_nonneg
  rw [mul_mul_mul_comm,← abs_mul,hdet',abs_one,one_mul,← sq] at h
  exact h


variable {n : ℕ} {K : Body n}

theorem polar_volume (hK : (0 : Ambient n) ∈ interior (K : Set (Ambient n))) :
    (∫ u : Directions n, K.innerSupportFun u.val ^ (-((n:ℝ)+1)) ∂area n) =
      ((n:ℝ)+1) * volume.real (K.polarBody hK : Set (Ambient n)) := by
  let L := K.polarBody hK
  have hL : Convex.IsStarBody (L : Set (Ambient n)) :=
    Convex.isStarBody_of_isCompact_convex L.isCompact L.convex
      (K.zero_mem_interior_polarBody hK)
  rw [← Convex.dualMixedVolume_zero_eq_volumeReal (K : Set (Ambient n)) hL,
    Convex.dualMixedVolume_def,finrank_euclideanSpace_fin,Nat.cast_add,Nat.cast_one,
    ← mul_assoc, mul_inv_cancel₀ (by positivity),one_mul]
  apply integral_congr_ae
  filter_upwards with u
  have hne : u.val ≠ 0 := by
    intro he
    have hu := u.property
    simp [he] at hu
  rw [Real.rpow_zero,one_mul,sub_zero,K.radialFun_polarBody_eq_inv_innerSupportFun hK hne,
    Real.rpow_neg ((ConvexBody.innerSupportFun_pos_iff hK).mpr hne).le,
    Real.inv_rpow ((ConvexBody.innerSupportFun_pos_iff hK).mpr hne).le]

/-- The equator perpendicular to any fixed direction is null. -/
theorem ae_inner_ne (v : Directions n) : ∀ᵐ u : Directions n ∂area n, ⟪v.val,u.val⟫ ≠ 0 := by
  let L := (ℝ ∙ v.val)ᗮ
  have hL : L ≠ ⊤ := by
    intro he
    have hh : v.val ∈ L := by rw [he]; exact Submodule.mem_top
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right,real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere,one_pow] at hh
    exact one_ne_zero hh
  rw [ae_iff]
  change (volume : Measure (Ambient n)).toSphere {u | ¬ ⟪v.val,u.val⟫ ≠ 0} = 0
  simp only [not_not]
  rw [Measure.toSphere_apply' _ (isClosed_eq (continuous_const.inner continuous_subtypeVal)
    continuous_const).measurableSet]
  apply mul_eq_zero_of_right
  apply measure_mono_null _ (Measure.addHaar_submodule _ L hL)
  rintro _ ⟨r,_,_,⟨u,hu,rfl⟩,rfl⟩
  exact L.smul_mem r (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hu)


def budget (n : ℕ) (V : ℝ) :=
  ((n:ℝ)+1) * (volume.real (closedBall (0 : Ambient n) ((n:ℝ)+1)) ^ 2 / V)

theorem polar_bound (M : Surface n) (hs : OriginSymmetric M.K)
    {V : ℝ} (hV : 0 < V) (hv : V ≤ vol M.K) :
    (∫ u, M.h u ^ (-((n:ℝ)+1)) ∂area n) ≤ budget n V := by
  have he : -M.K = M.K := by
    refine ConvexBody.eq_iff_forall_innerSupportFun_sphere_eq.mpr fun u => ?_
    rw [ConvexBody.innerSupportFun_neg]
    exact hs u
  have hsym : M.K.IsOriginSymmetric := by
    rw [ConvexBody.isOriginSymmetric_def]
    intro x hx
    have hu : -x ∈ -M.K := ConvexBody.mem_neg.mpr (by simpa using hx)
    rwa [he] at hu
  have hp := volume_product M.K M.origin hsym
  rw [finrank_euclideanSpace_fin,Nat.cast_add,Nat.cast_one] at hp
  change (∫ u : Directions n, M.K.innerSupportFun u.val ^ (-((n:ℝ)+1)) ∂area n) ≤ _
  rw [polar_volume M.origin,budget]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [le_div_iff₀' hV]
  exact (mul_le_mul_of_nonneg_right hv measureReal_nonneg).trans hp

def strip (v : Directions n) (t : ℝ) :=
  {u : Directions n | |⟪v.val,u.val⟫| ≤ t}

theorem strip_measurable (v : Directions n) (t : ℝ) : MeasurableSet (strip v t) :=
  (isClosed_le (continuous_const.inner continuous_subtypeVal).abs continuous_const).measurableSet

/-- Lemma 4.2 of [4]. If the integrals over arbitrarily thin strips exceeded
a fixed positive number, pass to a convergent subsequence of their normals.
Off the limiting equator the indicators eventually vanish. -/
theorem small_strip {w : Directions n → ℝ} (hw : Integrable w (area n)) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ t : ℝ, 0 < t ∧ ∀ v, (∫ u in strip v t, w u ∂area n) < δ := by
  by_contra! h
  let t (j : ℕ) := ((j:ℝ)+1)⁻¹
  choose v hv using fun j => h (t j) (by unfold t; positivity)
  obtain ⟨z,_,φ,hφ,hz⟩ :=
    isCompact_univ.tendsto_subseq (x:=v) (fun _ => mem_univ _)
  let A (i) := strip (v (φ i)) (t (φ i))
  have hm (i) : MeasurableSet (A i) := strip_measurable _ _
  have ht : Tendsto (t ∘ φ) atTop (𝓝 0) :=
    (tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop (R:=ℝ))).inv_tendsto_atTop.comp
      hφ.tendsto_atTop
  have hlim : ∀ᵐ u ∂area n, Tendsto (fun i => (A i).indicator w u) atTop (𝓝 0) := by
    filter_upwards [ae_inner_ne z] with u hu
    have hu' : Tendsto (fun i => |⟪(v (φ i)).val,u.val⟫|) atTop (𝓝 |⟪z.val,u.val⟫|) :=
      ((continuous_subtypeVal.tendsto z |>.comp hz).inner tendsto_const_nhds).abs
    apply tendsto_const_nhds.congr'
    obtain ⟨m,hm,hm'⟩ := exists_between (abs_pos.mpr hu)
    filter_upwards [ht.eventually (gt_mem_nhds hm),hu'.eventually (lt_mem_nhds hm')] with i hi hi'
    exact (Set.indicator_of_notMem (show u ∉ A i from not_le.mpr (hi.trans hi')) w).symm
  have hd := tendsto_integral_of_dominated_convergence (μ:=area n)
    (F:=fun i => (A i).indicator w) (f:=fun _ => 0)
    (fun u => ‖w u‖)
    (fun i => hw.aestronglyMeasurable.indicator (hm i))
    hw.norm (fun i => Eventually.of_forall fun u => by
      by_cases hi : u ∈ A i <;> simp [hi]) hlim
  simp only [integral_indicator (hm _),integral_zero] at hd
  obtain ⟨i,hi⟩ := (hd.eventually (gt_mem_nhds hδ)).exists
  exact (hv (φ i)).not_gt hi

variable {q r E V : ℝ} {Φ : ℝ → ℝ} {w : Directions n → ℝ}

/-- The bound near zero extends to (0,r] by monotonicity, as in (11)
of [4]. -/
theorem grow (hm : AntitoneOn Φ (Ioi 0)) (hp : ∀ s, 0 < s → 0 < Φ s)
    (hq : q < 0) (hg : ∃ C : ℝ, ∀ᶠ s in 𝓝[>] (0:ℝ), Φ s ≤ C * s ^ q)
    (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ s, 0 < s → s ≤ r → Φ s ≤ C * s ^ q := by
  obtain ⟨C,hC⟩ := hg
  obtain ⟨δ,hδ,h⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hC
  change 0 < δ at hδ
  have h₀ : 0 < Φ δ / r ^ q := div_pos (hp _ hδ) (Real.rpow_pos_of_pos hr _)
  refine ⟨max C (Φ δ / r ^ q), h₀.trans_le (le_max_right _ _),fun s hs hsr => ?_⟩
  rcases le_total s δ with he|he
  · have hh : Φ s ≤ C * s ^ q := h ⟨hs,he⟩
    exact hh.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hs.le _))
  apply (hm hδ hs he).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hs.le q))
  exact (div_mul_cancel₀ _ (Real.rpow_pos_of_pos hr q).ne').symm.le.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hs hsr hq.le) h₀.le)

theorem sublevel_subset (M : Surface n) (hs : OriginSymmetric M.K)
    {t : ℝ} (ht : 0 < t) (u : Directions n) (hu : r / t < M.h u) (hr : 0 < r) :
    ∃ v, {y : Directions n | M.h y < r} ⊆ strip v t := by
  obtain ⟨x,hx,hxu⟩ := M.K.exists_mem_inner_eq_innerSupportFun u.val
  have hxr : r / t < ‖x‖ := hu.trans_le (by
    change M.K.innerSupportFun u.val ≤ _
    rw [← hxu]
    simpa using real_inner_le_norm x u.val)
  have hn := (div_pos hr ht).trans hxr
  have hx' := norm_pos_iff.mp hn
  refine ⟨dir x hx',fun y hy => ?_⟩
  have he : ‖x‖ * |⟪(dir x hx').val,y.val⟫| ≤ M.h y := support_diameter hs hx hx' y
  exact le_of_mul_le_mul_left ((he.trans (show M.h y ≤ r from le_of_lt hy)).trans
    ((div_lt_iff₀ ht).mp hxr).le) hn

/-- The Hölder estimate on the sublevel set in [4, Lemma 4.3]. -/
theorem holder (M : Surface n) (hs : OriginSymmetric M.K) (hV : 0 < V)
    (hv : V ≤ vol M.K) (hw : Continuous w) (hw₀ : ∀ u, 0 < w u)
    {p s : ℝ} (hc : p.HolderConjugate s) (he : q*p = -((n:ℝ)+1))
    (S : Set (Directions n)) :
    (∫ u in S, M.h u ^ q * w u ∂area n) ≤
      (budget n V) ^ (1 / p) * (∫ u in S, w u ^ s ∂area n) ^ (1 / s) := by
  have hu (z : ℝ) : Continuous (fun u => M.h u ^ z) :=
    M.h.continuous.rpow_const (fun u => Or.inl (M.pos u).ne')
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=(area n).restrict S) hc
    (f:=fun u => M.h u ^ q) (g:=w)
    (Eventually.of_forall fun u => Real.rpow_nonneg (M.pos u).le _)
    (Eventually.of_forall fun u => (hw₀ u).le)
    ((hu q).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hw.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have ee (u) : (M.h u ^ q) ^ p = M.h u ^ (-((n:ℝ)+1)) := by
    rw [← Real.rpow_mul (M.pos u).le,he]
  simp_rw [ee] at hh
  have hS : (∫ u in S, M.h u ^ (-((n:ℝ)+1)) ∂area n) ≤ budget n V :=
    (setIntegral_le_integral (cint (hu _)) (Eventually.of_forall
      fun u => Real.rpow_nonneg (M.pos u).le _)).trans (polar_bound M hs hV hv)
  exact hh.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (integral_nonneg fun u => Real.rpow_nonneg (M.pos u).le _) hS hc.one_div_nonneg)
    (Real.rpow_nonneg (integral_nonneg fun u => Real.rpow_nonneg (hw₀ u).le _) _))

theorem split (M : Surface n) (hc : ContinuousOn Φ (Ioi 0)) (hp : ∀ s, 0 < s → 0 < Φ s)
    (hm : AntitoneOn Φ (Ioi 0)) (hw : Continuous w) (hw₀ : ∀ u, 0 < w u)
    (hr : 0 < r) {C : ℝ} (hg : ∀ s, 0 < s → s ≤ r → Φ s ≤ C * s ^ q) :
    (∫ u, w u * Φ (M.h u) ∂area n) ≤
      C * (∫ u in {y | M.h y < r}, M.h u ^ q * w u ∂area n) +
      (∫ u, w u ∂area n) * Φ r := by
  let S := {y | M.h y < r}
  have hS : MeasurableSet S := (isOpen_lt M.h.continuous continuous_const).measurableSet
  have hi : Integrable (fun u => w u * Φ (M.h u)) (area n) :=
    cint (hw.mul (hc.comp_continuous M.h.continuous fun u => M.pos u))
  rw [← integral_add_compl hS hi,← integral_const_mul,← integral_mul_const]
  apply add_le_add
  · have hu : Continuous (fun u => M.h u ^ q) :=
      M.h.continuous.rpow_const (fun u => Or.inl (M.pos u).ne')
    refine setIntegral_mono_on hi.integrableOn
      (((cint (hu.mul hw)).const_mul C).integrableOn) hS ?_
    intro u hu
    rw [← mul_assoc, mul_comm _ (w u)]
    exact mul_le_mul_of_nonneg_left (hg _ (M.pos u) (le_of_lt hu)) (hw₀ u).le
  · have hj : Integrable (fun u => w u * Φ r) (area n) := (cint hw).mul_const _
    refine le_trans ?_ (setIntegral_le_integral (s:=Sᶜ) hj (Eventually.of_forall
      fun u => mul_nonneg (hw₀ u).le (hp _ hr).le))
    exact setIntegral_mono_on hi.integrableOn hj.integrableOn hS.compl
      (fun u hu => mul_le_mul_of_nonneg_left (hm hr (M.pos u) (not_lt.mp hu)) (hw₀ u).le)

end Polar

open Polar

/-- Lemma 3.3, case (3-c). The Hölder exponents are
−(n+1)/q and (n+1)/(n+1+q). -/
theorem case_c {n : ℕ} (hn : 0 < n) {f : Profile n} {μ : Measure (Directions n)}
    [IsFiniteMeasure μ] (d : Datum f μ) {Φ : ℝ → ℝ} (hc : ContinuousOn Φ (Ioi 0))
    (hp : ∀ s, 0 < s → 0 < Φ s) (hm : AntitoneOn Φ (Ioi 0))
    (ht : Tendsto Φ atTop (𝓝 0)) {q : ℝ} (hq : -(n:ℝ)-1 < q) (hq' : q < 0)
    (hg : ∃ C : ℝ, ∀ᶠ s in 𝓝[>] (0:ℝ), Φ s ≤ C * s ^ q)
    {E V : ℝ} (he : 0 < E) (hv : 0 < V) :
    ∃ B : ℝ, 0 < B ∧ ∀ M : Surface n, OriginSymmetric M.K → V ≤ vol M.K →
      entropy μ Φ M = E → ∀ u, M.h u ≤ B := by
  let w (u : Directions n) := 1 / f u
  have hw : Continuous w := continuous_const.div f.continuous (fun u => (d.pos u).ne')
  have hw₀ (u) : 0 < w u := one_div_pos.mpr (d.pos u)
  have ht' : Tendsto (fun r => (∫ u, w u ∂area n) * Φ r) atTop (𝓝 0) := by
    simpa using ht.const_mul (∫ u, w u ∂area n)
  obtain ⟨r,hr,hr'⟩ :=
    ((eventually_gt_atTop 0).and (ht'.eventually (gt_mem_nhds (half_pos he)))).exists
  obtain ⟨C,hC,hg'⟩ := grow hm hp hq' hg hr
  let p := -((n:ℝ)+1) / q
  let s := Real.conjExponent p
  have h₁ : 1 < p := (lt_div_iff_of_neg hq').mpr (by linarith only [hq])
  have hs : p.HolderConjugate s := Real.HolderConjugate.conjExponent h₁
  have heq : q*p = -((n:ℝ)+1) := mul_div_cancel₀ _ hq'.ne
  have hB : 0 ≤ budget n V := by
    unfold budget
    exact mul_nonneg (add_nonneg (Nat.cast_pos.mpr hn).le zero_le_one)
      (div_nonneg (sq_nonneg _) hv.le)
  let A := budget n V ^ (1 / p)
  have hA : 0 ≤ A := Real.rpow_nonneg hB _
  have small : Tendsto (fun δ : ℝ => C * (A * δ^(1/s))) (𝓝[>] 0) (𝓝 0) := by
    have hu : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [Real.zero_rpow hs.symm.one_div_ne_zero,mul_zero] using
      ((hu.rpow_const (Or.inr hs.symm.one_div_nonneg)).const_mul A).const_mul C
  obtain ⟨δ,hδ,hδ'⟩ :=
    (eventually_mem_nhdsWithin.and (small.eventually (gt_mem_nhds (half_pos he)))).exists
  let g (u : Directions n) := w u ^ s
  have hg₀ (u) : 0 ≤ g u := Real.rpow_nonneg (hw₀ u).le _
  have hi : Integrable g (area n) := cint (hw.rpow_const (fun u => Or.inl (hw₀ u).ne'))
  obtain ⟨t,ht₀,hw'⟩ := small_strip hi hδ
  refine ⟨r/t,div_pos hr ht₀,fun M hsym hV hE u => ?_⟩
  by_contra! hhu
  obtain ⟨v,hv'⟩ := sublevel_subset M hsym ht₀ u hhu hr
  let S := {y | M.h y < r}
  have hlow : (∫ y in S, g y ∂area n) ≤ δ := by
    refine le_trans ?_ (hw' v).le
    exact setIntegral_mono_set hi.integrableOn (Eventually.of_forall hg₀)
      (Eventually.of_forall fun _ h => hv' h)
  have hbound : (∫ y in S, M.h y ^ q * w y ∂area n) ≤ A * δ^(1/s) :=
    (holder M hsym hv hV hw hw₀ hs heq S).trans
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (integral_nonneg hg₀) hlow hs.symm.one_div_nonneg) hA)
  unfold entropy at hE
  rw [d.integrate] at hE
  have hsplit := Polar.split M hc hp hm hw hw₀ hr hg'
  rw [show (∫ u, w u * Φ (M.h u) ∂area n) = E from hE] at hsplit
  have hlt := add_lt_add ((mul_le_mul_of_nonneg_left hbound hC.le).trans_lt hδ') hr'
  rw [add_halves] at hlt
  exact hlt.not_ge hsplit

end Orlicz
