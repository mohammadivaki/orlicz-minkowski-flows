import Orlicz.ForcedInitial
/-! The construction extends the short-time argument in
`ParabolicCurvature.ParabolicLocal` and `ParabolicCurvature.Analysis`
to a perturbation of the initial support and a scalar function of time.
The linear solver is frozen at the limiting initial hypersurface. -/

noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff NNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical ChristoffelMinkowski.Short
open TauCeti TauCeti.ParabolicSpaceTime
open ParabolicCurvature.Analysis

namespace Orlicz.Forced

variable {α : ℝ≥0} {T : ℝ} {n : ℕ}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 900000

attribute [local instance] derivativesGroup derivativesSpace bilinearGroup bilinearSpace
  dualGroup dualSpace derivativesFinite

variable {s : Ambient n → ℝ} {G : Point n → ℝ} {U : Set (Point n)}

variable {D : Problem α T G U s} {S : Seed D}
theorem uniform_problem (hα : 0 < α) (hα₁ : α < 1)
    (ho : IsOpen U) (hg : ContDiffOn ℝ ∞ G U)
    (hs : Newton.Smooth s) (hi : ∀ x : Directions n, data s x.val ∈ U)
    (he : Elliptic (ParabolicCurvature.Analysis.rate G s)) :
    ∃ ε τ : ℝ, 0 < ε ∧ 0 < τ ∧ ∀ T ∈ Ioc 0 τ,
      ∃ D : Problem α T G U s, D.ε = ε ∧ ‖D.b‖ ≤ ε/3 := by
  have h (x : Directions n) : ContDiffAt ℝ ∞ G (data s x.val) :=
    hg.contDiffAt (ho.mem_nhds (hi x))
  have hd : SmoothRate (ParabolicCurvature.Analysis.rate G s) :=
    fun x => ((h x).fderiv_right (m:=∞) (by simp)).comp x.val (data_cd hs x)
  have hf : Newton.Smooth (ParabolicCurvature.Analysis.speed G s) :=
    fun x => (h x).comp x.val (data_cd hs x)
  let A := Set.range (fun x : Directions n => data s x.val)
  have hA : IsCompact A := isCompact_range (continuous_iff_continuousAt.mpr fun x =>
    (data_cd hs x).continuousAt.comp (f:=Subtype.val) continuous_subtypeVal.continuousAt)
  obtain ⟨r,hr,hU⟩ := hA.exists_cthickening_subset_open ho (Set.range_subset_iff.mpr hi)
  obtain ⟨F,hF,hc,hg'⟩ := extend_smooth G (hA.cthickening (r:=r)) ho hU hg
  obtain ⟨M,hM,ht⟩ := static_smooth hα hα₁.le (data_cd hs)
  obtain ⟨τ,K,hτ,hK,hW⟩ := linear_solver hd he hα hα₁
  obtain ⟨L,hL,hP⟩ := post_exists hF hc hM.le
  obtain ⟨R,ε,hR,hε,hsc⟩ := Contraction.scales_exist hK hL hr
  obtain ⟨d,hD,hb⟩ := seed_small hα hα₁.le (by positivity : 0 < ε/3) hf
  refine ⟨ε,min τ (min d 1),hε,lt_min hτ (lt_min hD one_pos),?_⟩
  rintro T ⟨hT,ht'⟩
  obtain ⟨Z,hz,hZ⟩ := ht T
  obtain ⟨W,hw,hsolve⟩ := hW hT (ht'.trans (min_le_left _ _))
  obtain ⟨P,hp⟩ := hP α (Cyl (Directions n) T) inferInstance
  obtain ⟨b,hbe,hb'⟩ := hb T hT (ht'.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hz' (p) : Z p ∈ A := ⟨p.val.space,(hz p).symm⟩
  refine ⟨⟨hα,hα₁,hd,he,hs,hf,hT,ht'.trans ((min_le_right _ _).trans (min_le_right _ _)),R,K,L,ε,Z,W,P,b,hz,hsolve,hp.frozen hw hZ,hsc,(by linarith),hb',?_,?_,?_⟩,rfl,hbe⟩
  · intro Y Z p q h
    rw [hp.value,hp.value,h]
  · intro Y hy q
    rw [mem_closedBall,dist_eq_norm] at hy
    have hh : Y q ∈ cthickening r A := by
      apply mem_cthickening_of_dist_le _ _ _ _ (hz' q)
      rw [dist_eq_norm,← HolderSpace.sub_apply]
      exact ((Y-Z).norm_apply_le _).trans (hy.trans hR)
    exact ⟨hU hh,(hp.value _ _).trans (hg' _ hh).self_of_nhds⟩
  · intro Y q
    rw [hp.rate,(hg' _ (self_subset_cthickening A (hz' q))).fderiv_eq,hz]
    rfl


theorem time_small (n : ℕ) (hα : 0 < α) (hα₁ : α ≤ 1) {ε B : ℝ}
    (hε : 0 < ε) (hB : 0 < B) :
    ∃ U : ℝ, 0 < U ∧ ∀ T ∈ Ioc 0 U, ∀ a : ℝ → ℝ, Continuous a → (∀ t, |a t| ≤ B) →
      ∃ V : Jets n α T, ‖V‖ ≤ ε ∧ (∀ p, V p = primitive a p.val.time • offset p.val.space.val) ∧
        ∀ {x : Ambient n} {Q : Ambient n → Rotation n}, SmoothRotations Q x →
          ContDiffAt ℝ ∞ (fun y => twist (Q y) V) x := by
  have hc : ∀ x : Directions n, ContDiffAt ℝ ∞ offset x.val :=
    fun _ => contDiffAt_const.prodMk contDiffAt_id
  obtain ⟨K,hK,h⟩ := static_smooth hα hα₁ hc
  obtain ⟨U,hU,hU',ht⟩ := short_scale (B*K) hε
  refine ⟨U,hU,?_⟩
  rintro T ⟨hT,hu⟩ a ha hb
  obtain ⟨W,hw,hW⟩ := h T
  have hl := liftPrimitive_spec n hα hα₁ hT (hu.trans hU') ha hB.le hb
  let V := liftPrimitive n α T a
  refine ⟨ParabolicCurvature.Analysis.product V W,?_,?_,?_⟩
  · apply (ParabolicCurvature.Analysis.product_norm V W).trans
    apply (mul_le_mul hl.2 hW (norm_nonneg _) (by positivity)).trans
    rw [mul_assoc]
    exact ht T hT hu
  · intro p
    rw [ParabolicCurvature.Analysis.product_apply,hw,show V p = _ from hl.1 p]
  intro x Q hQ
  have he (y) : twist (Q y) (ParabolicCurvature.Analysis.product V W) =
      ParabolicCurvature.Analysis.product V (twist (Q y) W) := by
    ext1 p
    rw [twist_apply,ParabolicCurvature.Analysis.product_apply,ParabolicCurvature.Analysis.product_apply,
      twist_apply]
    unfold V
    rw [hl.1,hl.1]
    simp only [rotateSlab,time_slabMk,coe_slabTime]
  simp_rw [he]
  exact (ParabolicCurvature.Analysis.product V).contDiff.contDiffAt.comp x
    (twist_static hα hα₁ hc hw hQ)

theorem common_time (hα : 0 < α) (hα₁ : α < 1)
    (ho : IsOpen U) (hg : ContDiffOn ℝ ∞ G U)
    {M : Surface n} {Y : ℕ → Surface n} (h : SmoothLimit atTop Y M)
    (hi : ∀ x : Directions n, data M.K.innerSupportFun x.val ∈ U)
    (he : Elliptic (ParabolicCurvature.Analysis.rate G M.K.innerSupportFun))
    {B : ℝ} (hB : 0 < B) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ᶠ i in atTop, ∀ T ∈ Ioc 0 τ,
      ∀ η : C(Icc (0:ℝ) T,ℝ), ‖η‖ ≤ B →
      ∃ (D : Problem α T G U M.K.innerSupportFun) (S : Seed D),
        S.d = (Y i).K.innerSupportFun ∧ S.q 0 = 0 ∧
        ∀ t : Icc (0:ℝ) T, HasDerivAt S.q (1-η t) t := by
  obtain ⟨ε,τ,hε,hτ,hd⟩ :=
    uniform_problem hα hα₁ ho hg (Scalar.support_smooth M) hi he
  have he' : 0 < ε/3 := by positivity
  obtain ⟨v,hv,ht⟩ := time_small n hα hα₁.le he' (by positivity : 0 < 1+B)
  refine ⟨min τ v,lt_min hτ hv,?_⟩
  filter_upwards [initial_small h hα hα₁.le he'] with i hi'
  rintro T ⟨hT,hu⟩ η hη
  obtain ⟨D,rfl,hD⟩ := hd T ⟨hT,hu.trans (min_le_left _ _)⟩
  obtain ⟨V,hV,hv'⟩ := hi' T
  let a := fun t => 1 - η (projIcc 0 T hT.le t)
  have hc : Continuous a := continuous_const.sub (η.continuous.comp continuous_projIcc)
  have hb (t) : |a t| ≤ 1 + B := by
    exact (abs_sub _ _).trans (add_le_add abs_one.le ((η.norm_coe_le_norm _).trans hη))
  obtain ⟨W,hW,hw,hw'⟩ := ht T ⟨hT,hu.trans (min_le_right _ _)⟩ a hc hb
  have hs := Scalar.support_smooth (Y i)
  have H : ‖D.b + V + W‖ ≤ D.ε := by
    linarith [norm_add_le D.b V,norm_add_le (D.b+V) W]
  refine ⟨D,⟨_,hs,primitive a,_,H,?_,?_⟩,rfl,primitive_zero _,fun t => ?_⟩
  · intro x t
    rw [HolderSpace.add_apply,HolderSpace.add_apply,hw,hv',space_slabMk,time_slabMk]
  · intro x Q hQ
    have hc' (x : Directions n) :=
      (data_cd hs x).sub (data_cd (Scalar.support_smooth M) x)
    simp_rw [map_add]
    exact ((D.seed_orbit hQ).add (twist_static hα hα₁.le hc' hv' hQ)).add (hw' hQ)
  · change HasDerivAt (primitive a) _ _
    have hh := primitive_rate hc (t:ℝ)
    unfold a at hh
    rwa [projIcc_of_mem _ t.prop] at hh

end Orlicz.Forced
