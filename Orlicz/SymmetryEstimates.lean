import Orlicz.SymmetryRotation

/-! # The finite-time bound in the comparison argument -/

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace Orlicz

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 600000

variable {n : ℕ} {a b t T : ℝ} {f : Profile n} {ϕ : ℝ → ℝ}
    {X : Path n} {μ : Measure (Directions n)} {G : Symmetry n}
    {u : Directions n} {M : Surface n} {R : Ambient n ≃ₗᵢ[ℝ] Ambient n}

open Newton (sphereIso)

namespace Path

/-- Smoothness in space and time yields continuity of the curvature
density, independently of any choice of principal axes. -/
theorem SmoothTime.det_cont (H : X.SmoothTime) (hn : 0 < n) :
    Continuous X.det := by
  apply continuous_iff_continuousAt.mpr
  intro p
  obtain ⟨T,ht,_,g,hg,hc⟩ := H p.1.val p.1.prop
  obtain ⟨x,hx,hs⟩ := Space.lift_path (s:=X.h) hg hc
  let A := Space.model n n hn
  let F (q : X.Points) := A.P (x q.1.val)
  have hc' : ContinuousAt F p :=
    A.continuous.continuousAt.comp (f:=fun q : X.Points => x q.1.val)
      ((hx _ ⟨X.times p.1.prop,ht⟩).continuousAt.comp (f:=fun q : X.Points => q.1.val)
        (continuous_subtypeVal.comp continuous_fst).continuousAt)
  have hd : ContinuousAt (fun q : X.Points => F q q.2) p :=
    hc'.eval continuous_snd.continuousAt
  apply hd.congr_of_eventuallyEq
  filter_upwards [((continuous_subtypeVal.comp continuous_fst).tendsto p).eventually
    (gt_mem_nhds ht)] with q hq
  have he : A.S (x q.1.val) = X.h q.1.val := hs _ ⟨X.times q.1.prop,hq⟩
  exact (congrFun (A.prescribed _ _ (Path.presented A he)) q.2).symm

end Path

namespace Symmetry

def slab (n : ℕ) (T : ℝ) := Icc 0 T ×ˢ (univ : Set (Directions n))

theorem slab_compact (n : ℕ) (T : ℝ) : IsCompact (slab n T) :=
  isCompact_Icc.prod isCompact_univ

theorem slab_continuous {F : X.Points → ℝ} (hc : Continuous F) (ht : T ∈ X.D)
    {g : ℝ → Directions n → ℝ} (he : ∀ q : X.Points, g q.1.val q.2 = F q) :
    ContinuousOn g.uncurry (slab n T) := by
  have hD : Icc 0 T ⊆ X.D := X.interval.ordConnected.out X.start ht
  apply continuousOn_iff_continuous_domRestrict.mpr
  let ψ : slab n T → X.Points := fun q => (⟨q.val.1,hD q.prop.1⟩,q.val.2)
  have hc' : Continuous ψ :=
    (continuous_subtypeVal.fst.subtype_mk _).prodMk continuous_subtypeVal.snd
  exact (hc.comp hc').congr (fun q => (he (ψ q)).symm)

theorem height_continuous (H : X.SmoothTime) (ht : T ∈ X.D) :
    ContinuousOn (fun p : ℝ × Directions n => X.h p.1 p.2) (slab n T) :=
  slab_continuous H.height_cont ht (g:=fun t u => X.h t u) (fun _ => rfl)

theorem rotated_continuous (H : X.SmoothTime) (ht : T ∈ X.D)
    (R : Ambient n ≃ₗᵢ[ℝ] Ambient n) :
    ContinuousOn (fun p : ℝ × Directions n => X.h p.1 (sphereIso R p.2)) (slab n T) := by
  let ψ : ℝ × Directions n → ℝ × Directions n := fun p => (p.1,sphereIso R p.2)
  have hc : Continuous ψ := continuous_fst.prodMk ((sphereIso R).continuous.comp continuous_snd)
  have hm : MapsTo ψ (slab n T) (slab n T) := fun _ hp => ⟨hp.1,trivial⟩
  have he := (height_continuous H ht).comp hc.continuousOn hm
  exact he

theorem lipschitz (A : Orlicz.Speed ϕ) (H : X.SmoothTime) (ht : T ∈ X.D) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc 0 T, ∀ u v : Directions n, X.h t u ≤ X.h t v →
      X.h t v ^ n * ϕ (X.h t v) - X.h t u ^ n * ϕ (X.h t u) ≤
        L * (X.h t v - X.h t u) := by
  let K := (fun p : ℝ × Directions n => X.h p.1 p.2) '' slab n T
  have hc : IsCompact K := (slab_compact n T).image_of_continuousOn (height_continuous H ht)
  let g := fun s : ℝ => s^n * ϕ s
  have hs : LocallyLipschitzOn K g := by
    intro x hx
    have hp : 0 < x := by
      obtain ⟨q,_,rfl⟩ := hx
      exact (X.M _).pos _
    have hd : ContDiffAt ℝ 1 g x :=
      (contDiffAt_id.pow n).mul ((A.smooth.contDiffAt (Ioi_mem_nhds hp)).of_le (by simp))
    obtain ⟨B,U,hU,h⟩ := hd.exists_lipschitzOnWith
    exact ⟨B,U,mem_nhdsWithin_of_mem_nhds hU,h⟩
  obtain ⟨L,hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hc hs
  refine ⟨L,by positivity,?_⟩
  intro t ht' u v h
  have hm (w) : X.h t w ∈ K := ⟨(t,w),⟨ht',trivial⟩,rfl⟩
  have he := hL.dist_le_mul _ (hm v) _ (hm u)
  rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h)] at he
  exact (le_abs_self _).trans he

theorem coefficient_bound (H : X.Evolution f ϕ) (ht : T ∈ X.D)
    (R : Ambient n ≃ₗᵢ[ℝ] Ambient n) :
    ∃ B, ∀ t ∈ Icc 0 T, ∀ u : Directions n,
      f u * (X.M t).σ u * X.h t (sphereIso R u) / (X.h t u)^n ≤ B := by
  have hσ := slab_continuous (H.smooth.det_cont H.frame.hn) ht
    (g:=fun t u => (X.M t).σ u) (fun _ => rfl)
  have hc := (((f.continuous.comp continuous_snd).continuousOn.mul hσ).mul
    (rotated_continuous H.smooth ht R)).div ((height_continuous H.smooth ht).pow n)
    (fun p _ => (pow_pos ((X.M p.1).pos p.2) n).ne')
  obtain ⟨B,hB⟩ := (slab_compact n T).exists_bound_of_continuousOn hc
  refine ⟨B,fun t ht' u => ?_⟩
  exact (le_abs_self _).trans (hB (t,u) ⟨ht',trivial⟩)

end Symmetry

end Orlicz
