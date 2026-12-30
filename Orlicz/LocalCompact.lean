import Orlicz.LocalCompactJets
import ParabolicCurvature.MovingJets
import ParabolicCurvature.RootNewton
import ParabolicCurvature.TangentBounds

/-! # Smooth precompactness for the local support equation

Take a Hausdorff limit and use the bounds for the derivatives of the
homogeneous supports to obtain smooth convergence. The lower bounds for
the supports and the principal radii pass to the limit. The area densities
converge uniformly since the top Newton polynomial depends smoothly on
the admissible two-jet.
-/

noncomputable section

open Set Filter Topology Metric
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open ParabolicCurvature ParabolicCurvature.Analysis ParabolicCurvature.Evolution

namespace Orlicz.Scalar

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000


open Continuation (JetBound tube tube_open tube_sphere directionOf)
open ConvexBody

variable {n : ℕ} {P P' : Point n → ℝ} {M : Surface n} {X : Path n}

/-- Hausdorff convergence and derivative bounds on a fixed neighborhood
of the sphere imply smooth convergence of the homogeneous supports. -/
theorem supports_limit {S : ℕ → Surface n} {K : Body n}
    (hk : Tendsto (fun i => (S i).K) atTop (𝓝 K))
    (hj : ∀ m, JetBound (tube n) (fun i => (S i).K.innerSupportFun) m) :
    Newton.Smooth K.innerSupportFun ∧
    ∀ m : ℕ, TendstoUniformlyOn (fun i => iteratedFDeriv ℝ m (S i).K.innerSupportFun)
      (iteratedFDeriv ℝ m K.innerSupportFun) atTop (sphere 0 1) := by
  let u := fun t : ℝ => (S ⌊t⌋₊).K.innerSupportFun
  have hp (x : Ambient n) (_ : x ∈ tube n) :
      Tendsto (fun t => u t x) atTop (𝓝 (K.innerSupportFun x)) := by
    have hc : Continuous (fun L : Body n => supp L (directionOf x)) :=
      (continuous_eval_const _).comp supp_cont
    have he (L : Body n) : L.innerSupportFun x = ‖x‖ * supp L (directionOf x) := by
      change _ = ‖x‖ * L.innerSupportFun (directionOf x).val
      rw [← innerSupportFun_smul_of_nonneg _ _ (norm_nonneg _),norm_smul_directionOf]
    unfold u
    simp_rw [he]
    exact tendsto_const_nhds.mul (((hc.tendsto K).comp hk).comp tendsto_nat_floor_atTop)
  choose C hC using fun m => (hj m).bound m le_rfl
  obtain ⟨hs,hd⟩ := smooth_limit_of_pointwise (f:=u) (C:=C) (tube_open n) (tube_sphere n)
    (fun t _ x hx => ((hj 0).smooth ⌊t⌋₊ x hx).contDiffWithinAt)
    (fun m t _ => hC m ⌊t⌋₊) hp
  refine ⟨fun x => hs x.val x.prop,fun m => ?_⟩
  simpa only [u,Function.comp_def,Nat.floor_natCast] using
    (hd m).comp_tendsto (tendsto_natCast_atTop_atTop (R:=ℝ))

private theorem data_limit {S : ℕ → Surface n} {K : Body n}
    (hs : Newton.Smooth K.innerSupportFun)
    (hj : ∀ m : ℕ, TendstoUniformlyOn (fun i => iteratedFDeriv ℝ m (S i).K.innerSupportFun)
      (iteratedFDeriv ℝ m K.innerSupportFun) atTop (sphere 0 1))
    {x : Directions n} {y : ℕ → Directions n} (hy : Tendsto y atTop (𝓝 x)) :
    Tendsto (fun i => data (S i).K.innerSupportFun (y i).val) atTop
      (𝓝 (data K.innerSupportFun x.val)) := by
  let u := fun t : ℝ => (S ⌊t⌋₊).K.innerSupportFun
  have hu : Analysis.Converges u K.innerSupportFun :=
    fun m => (hj m).comp_tendsto tendsto_nat_floor_atTop
  have hz : Tendsto (fun t : ℝ => y ⌊t⌋₊) atTop (𝓝 x) :=
    hy.comp tendsto_nat_floor_atTop
  simpa only [u,Function.comp_def,Nat.floor_natCast] using
    (Ray.moving_jet hs hu le_rfl hz).comp (tendsto_natCast_atTop_atTop (R:=ℝ))

private theorem density_eq (M : Surface n) (x : Directions n) :
    radiusPolynomial n (data M.K.innerSupportFun x.val) = M.σ x := by
  let z := data M.K.innerSupportFun x.val
  obtain ⟨_,e,he,hd⟩ := initial_radii M x
  have hu : unitNormal z = z.1.1 := by rw [unitNormal,he.unit,inv_one,one_smul]
  have hD : compression z e = Matrix.diagonal (M.radii x) := by
    ext i j
    have hd' (a b : Fin n) : ⟪e a,z.1.2.2 (e b)⟫ = Newton.diag (M.radii x) a b :=
      congrFun (congrFun hd a) b
    by_cases hij : i = j
    · subst j
      simp [compression,hd',Newton.diag]
    simp [compression,hd',Newton.diag,hij,Ne.symm hij]
  exact (radiusPolynomial_diagonal (hu.symm ▸ he) hD n).trans (M.density x)

theorem density_limit {S : ℕ → Surface n} {L : Surface n}
    (hj : SmoothLimit atTop S L) :
    Tendsto (fun i => (S i).σ) atTop (𝓝 L.σ) := by
  apply ContinuousMap.tendsto_iff_tendstoUniformly.mpr
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  by_contra hn
  rw [eventually_atTop] at hn
  push Not at hn
  choose t ht y hy using hn
  obtain ⟨x,_,j,hj',hx⟩ := isCompact_univ.tendsto_subseq (x:=y) (fun _ => mem_univ _)
  have ht' : Tendsto t atTop atTop := tendsto_atTop_mono ht tendsto_id
  have hd := data_limit (S:=S ∘ t ∘ j) (support_smooth L)
    (fun m => (hj m).comp_tendsto (ht'.comp hj'.tendsto_atTop)) hx
  have hσ : Tendsto (fun i => (S (t (j i))).σ (y (j i))) atTop (𝓝 (L.σ x)) := by
    simp_rw [← density_eq]
    exact ((radiusPolynomial_smooth n ((initial L).2 x)).continuousAt.tendsto).comp hd
  have hu := ((L.σ.continuous.tendsto x).comp hx).dist hσ
  rw [dist_self] at hu
  obtain ⟨i,hi⟩ := (hu.eventually (gt_mem_nhds hε)).exists
  exact (hy (j i)).not_gt hi


/-- The uniform lower bound for the principal radii yields strict convexity
of the Hausdorff limit. -/
theorem strict_limit {S : ℕ → Surface n} {K : Body n} {a c : ℝ}
    (ha : 0 < a) (hc : 0 < c)
    (hh : ∀ i x, a ≤ (S i).h x) (hr : ∀ i x j, c ≤ (S i).radii x j)
    (hs : Newton.Smooth K.innerSupportFun)
    (hj : ∀ m : ℕ, TendstoUniformlyOn (fun i => iteratedFDeriv ℝ m (S i).K.innerSupportFun)
      (iteratedFDeriv ℝ m K.innerSupportFun) atTop (sphere 0 1)) :
    ∀ x : Directions n, data K.innerSupportFun x.val ∈ rootDomain n := by
  intro x
  have hd := data_limit (S:=S) hs hj (tendsto_const_nhds (x:=x))
  have ht : Tendsto (fun i => (S i).h x) atTop (𝓝 (K.innerSupportFun x.val)) :=
    ((show Continuous (fun z : Point n => z.1.2.1) from
      continuous_fst.snd.fst).tendsto _).comp hd
  refine ⟨norm_ne_zero_iff.mp ((unit_norm x).trans_ne one_ne_zero),
    ha.trans_le (ge_of_tendsto ht (Eventually.of_forall fun i => hh i x)),?_⟩
  intro v hv
  change ⟪x.val,v.val⟫ = 0 at hv
  let q := fun z : Point n => ⟪v.val,z.1.2.2 v.val⟫
  have hq : Continuous q :=
    continuous_const.inner (continuous_fst.snd.snd.clm_apply continuous_const)
  apply hc.trans_le
  apply ge_of_tendsto ((hq.tendsto _).comp hd)
  refine Eventually.of_forall fun i => ?_
  have h := radii_lower (initial_radii (S i) x) (hr i x) v.val
  change c * ‖Short.projection x.val v.val‖ ^ 2 ≤ ⟪Short.projection x.val v.val,
    (data (S i).K.innerSupportFun x.val).1.2.2 (Short.projection x.val v.val)⟫ at h
  rw [Short.projection_apply,Newton.project,hv,zero_smul,sub_zero,unit_norm,one_pow,mul_one] at h
  exact h

theorem precompact_of_jets (hD : X.D = Ici 0)
    (hj : ∀ m, JetBound (tube n) (fun t : Ici (0:ℝ) => (X.M t.val).K.innerSupportFun) m)
    (r : X.Regular) (hc : X.Controlled) : X.Precompact := by
  obtain ⟨a,b,ha,hb,h⟩ := hc
  obtain ⟨c,d,hc,_,hr⟩ := r
  intro t ht
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.eventually (eventually_ge_atTop (0:ℝ)))
  let u := fun i : ℕ => t (i+N)
  have ht' (i : ℕ) : u i ∈ Ici (0:ℝ) := hN _ (Nat.le_add_left _ _)
  have hd (i : ℕ) : u i ∈ X.D := by rw [hD]; exact ht' i
  have hf (i : ℕ) : (X.M (u i)).K ∈ Family n 0 b :=
    ⟨fun x => ⟨((X.M (u i)).pos x).le,(h ⟨⟨u i,hd i⟩,x⟩).1.2⟩,
      fun x => add_nonneg ((X.M (u i)).pos x).le ((X.M (u i)).pos (opposite x)).le⟩
  obtain ⟨K,_,j,hj',hk⟩ := (compact_family hb.le).tendsto_subseq hf
  let S := fun i => X.M (u (j i))
  have hS (m : ℕ) : JetBound (tube n) (fun i => (S i).K.innerSupportFun) m := by
    refine ⟨fun i => (hj m).smooth ⟨u (j i),ht' _⟩,fun l hl => ?_⟩
    obtain ⟨C,hC⟩ := (hj m).bound l hl
    exact ⟨C,fun i => hC ⟨u (j i),ht' _⟩⟩
  obtain ⟨hs,hlim⟩ := supports_limit (S:=S) hk hS
  have hi := strict_limit (S:=S) ha hc
    (fun i x => (h ⟨⟨u (j i),hd _⟩,x⟩).1.1)
    (fun i x l => ((hr ⟨⟨u (j i),hd _⟩,x⟩).2 l).1) hs hlim
  obtain ⟨L,hL⟩ := model hs hi
  have he : L.K = K := eq_iff_forall_innerSupportFun_sphere_eq.mpr fun x => (hL x).1
  subst K
  have hm : SmoothLimit atTop S L := hlim
  exact ⟨L,fun i => j i + N,fun _ _ h => Nat.add_lt_add_right (hj' h) N,
    hm,hk,density_limit hm⟩

/-- Smooth precompactness of the original path follows from the
parabolic estimates for the polar equation. -/
theorem precompact (H : Maximal P M X) (v : ℝ → Ambient n → ℝ)
    (h₀ : DualSupport.dual (v 0) = Analysis.normalize M.K.innerSupportFun)
    (G : Global P (rootDomain n) (fun t => DualSupport.dual (v t)))
    (G' : Global P' (rootDomain n) v)
    (B : Analysis.Bounds (rootDomain n) (Ici 0) v)
    (r : X.Regular) (hc : X.Controlled) : X.Precompact := by
  obtain ⟨hD,hj⟩ := H.support_jets v h₀ G G' B
  exact precompact_of_jets hD hj r hc

end Orlicz.Scalar
