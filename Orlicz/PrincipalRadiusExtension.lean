import Orlicz.PrincipalMotion

/-! # Smoothness and differentiation in time using spacetime extensions -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace Orlicz.Path
variable {n : ℕ} {X : Path n} {T : ℝ} {F : X.Points → ℝ} {g : ℝ → Ambient n → ℝ}

theorem shift_eventually (x : X.Points) (ht : x.1.val < T) (hD : Ico 0 T ⊆ X.D) :
    ∀ᶠ s in 𝓝[X.frame.side x] (0 : ℝ), x.1.val + s ∈ Ico 0 T ∧ x.1.val + s ∈ X.D := by
  suffices hh : ∀ᶠ s in 𝓝[X.frame.side x] (0 : ℝ), x.1.val + s ∈ Ico 0 T from
    hh.mono fun _ h => ⟨h, hD h⟩
  have hu : ∀ᶠ s in 𝓝 (0:ℝ), x.1.val + s < T :=
    (continuous_const.add continuous_id).continuousAt.eventually
      (gt_mem_nhds (by simpa using ht : x.1.val + (0:ℝ) < T))
  by_cases hz : x ∈ X.frame.init
  · filter_upwards [self_mem_nhdsWithin,hu.filter_mono nhdsWithin_le_nhds] with s hss hst
    rw [Regularity.Frame.side,ite_eq_left hz] at hss
    exact ⟨add_nonneg (X.times x.1.prop) hss,hst⟩
  have hp : 0 < x.1.val := lt_of_not_ge (fun hl => hz ⟨hl,mem_univ _⟩)
  have hl : ∀ᶠ s in 𝓝 (0:ℝ), 0 < x.1.val + s :=
    (continuous_const.add continuous_id).continuousAt.eventually
      (lt_mem_nhds (by simpa using hp : 0 < x.1.val + (0:ℝ)))
  exact ((hl.and hu).mono fun _ h => (show _ ∈ Ico 0 T from ⟨h.1.le,h.2⟩)).filter_mono
    nhdsWithin_le_nhds

theorem derivative_of_extension (x : X.Points) (ht : x.1.val < T) (hD : Ico 0 T ⊆ X.D)
    (he : ∀ y : X.Points, y.1.val < T → F y = g y.1.val y.2.val)
    (hc : ContDiffAt ℝ ∞ g.uncurry (x.1.val,x.2.val)) :
    HasDerivWithinAt (fun s => F (X.frame.τ x s)) (Space.dt g x.1.val x.2.val)
      (X.frame.side x) 0 := by
  have hd := Space.has_dt (g := g) (hc.differentiableAt (by simp))
  have hs : HasDerivAt (fun z => g z x.2.val) (Space.dt g x.1.val x.2.val)
      (x.1.val + 0) := by simpa using hd
  have hh : HasDerivAt (fun s => g (x.1.val+s) x.2.val) (Space.dt g x.1.val x.2.val) 0 := by
    simpa [Function.comp_def] using! hs.comp (0:ℝ) ((hasDerivAt_id' (0:ℝ)).const_add x.1.val)
  apply hh.hasDerivWithinAt.congr_of_eventuallyEq
  · filter_upwards [shift_eventually x ht hD] with s hs'
    change F (X.shift x s) = _
    rw [shift, dite_eq_left hs'.2]
    exact he _ hs'.1.2
  rw [X.frame.τ₀, add_zero]
  exact he x ht

theorem dt_of_extension (x : X.Points) (ht : x.1.val < T) (hD : Ico 0 T ⊆ X.D)
    (he : ∀ y : X.Points, y.1.val < T → F y = g y.1.val y.2.val)
    (hc : ContDiffAt ℝ ∞ g.uncurry (x.1.val,x.2.val)) :
    X.frame.dt F x = Space.dt g x.1.val x.2.val := by
  apply (derivative_of_extension x ht hD he hc).derivWithin
  unfold Regularity.Frame.side
  split
  · exact uniqueDiffWithinAt_Ici _
  · exact uniqueDiffWithinAt_Iic _

theorem smooth_of_extension
    (H : ∀ t ∈ X.D, ∃ T : ℝ, t < T ∧ Ico 0 T ⊆ X.D ∧
      ∃ g : ℝ → Ambient n → ℝ,
        (∀ y : X.Points, y.1.val < T → F y = g y.1.val y.2.val) ∧
        ∀ r ∈ Ico 0 T, ∀ u : Directions n, ContDiffAt ℝ ∞ g.uncurry (r,u.val)) :
    X.frame.smooth F := by
  refine ⟨?_, ?_, ?_⟩
  · change Continuous F
    apply continuous_iff_continuousAt.mpr
    intro x
    obtain ⟨T, ht, _, g, hg, hc⟩ := H x.1.val x.1.prop
    let ψ := fun y : X.Points => (y.1.val, y.2.val)
    have hcψ : Continuous ψ :=
      (continuous_subtypeVal.comp continuous_fst).prodMk (continuous_subtypeVal.comp continuous_snd)
    have h : ContinuousAt (g.uncurry ∘ ψ) x :=
      (hc x.1.val ⟨X.times x.1.prop, ht⟩ x.2).continuousAt.comp (f := ψ) hcψ.continuousAt
    apply h.congr_of_eventuallyEq
    filter_upwards [((continuous_subtypeVal.comp continuous_fst).tendsto x).eventually
      (gt_mem_nhds ht)] with y hy using hg y hy
  · intro x
    obtain ⟨T, ht, hD, g, hg, hc⟩ := H x.1.val x.1.prop
    exact (derivative_of_extension x ht hD hg
      (hc _ ⟨X.times x.1.prop,ht⟩ _)).differentiableWithinAt
  · intro x i
    obtain ⟨T, ht, _, g, hg, hc⟩ := H x.1.val x.1.prop
    apply X.angular_smooth (g := fun u => F (x.1,u)) _ x i
    intro u
    have hh : ContDiffAt ℝ ∞ (g x.1.val) u.val :=
      (hc _ ⟨X.times x.1.prop,ht⟩ u).comp (f := fun z => (x.1.val,z)) _
        (contDiffAt_const.prodMk contDiffAt_id)
    exact ⟨_, hh, Eventually.of_forall fun v => (hg (x.1,v) ht).symm⟩

theorem dt_height_extension (x : X.Points) (ht : x.1.val < T) (hD : Ico 0 T ⊆ X.D)
    (he : ∀ r ∈ Ico 0 T, g r = Spherical.extend (X.h r))
    (hc : ContDiffAt ℝ ∞ g.uncurry (x.1.val,x.2.val)) :
    X.frame.dt X.height x = Space.dt g x.1.val x.2.val := by
  refine dt_of_extension x ht hD ?_ hc
  intro y hy
  rw [he _ ⟨X.times y.1.prop,hy⟩, extend_dir]

theorem frame_sv (hs : X.SmoothTime) : X.frame.smooth (X.frame.dt X.height) := by
  apply smooth_of_extension
  intro t ht
  obtain ⟨T, ht', hD, g, hg, hc⟩ := hs t ht
  exact ⟨T, ht', hD, Space.dt g, fun y hy =>
    dt_height_extension y hy hD hg (hc _ ⟨X.times y.1.prop,hy⟩ _),
    fun r hr u => Space.smooth_dt (hc r hr u)⟩

end Orlicz.Path
