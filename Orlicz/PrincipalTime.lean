import Orlicz.PrincipalFrame
import Orlicz.PrincipalDerivative
noncomputable section
open Set Filter Topology MeasureTheory ConvexBody
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
namespace Orlicz
variable {n : ℕ}

open Regularity Homotopy GuanMa.Inverse
namespace Path
set_option maxHeartbeats 650000

variable {X : Path n} {T : ℝ} {g : ℝ → Ambient n → ℝ} {x : X.Points}

theorem shift_agrees (x : X.Points) (ht : x.1.val < T) (hT : Ico 0 T ⊆ X.D) :
    ∀ᶠ s in 𝓝[X.frame.side x] (0:ℝ),
      x.1.val+s ∈ Ico 0 T ∧ (X.shift x s).1.val = x.1.val+s := by
  have hu : ∀ᶠ s in 𝓝 (0:ℝ), x.1.val+s < T :=
    (continuous_const.add continuous_id).continuousAt.eventually
      (gt_mem_nhds (by simpa using ht : x.1.val + (0:ℝ) < T))
  have hl : ∀ᶠ s in 𝓝[X.frame.side x] (0:ℝ), 0 ≤ x.1.val+s := by
    by_cases hz : x ∈ X.frame.init
    · filter_upwards [self_mem_nhdsWithin] with s hss
      rw [Regularity.Frame.side,ite_eq_left hz] at hss
      exact add_nonneg (X.times x.1.prop) hss
    have hp : 0 < x.1.val := lt_of_not_ge (fun hl => hz ⟨hl,mem_univ _⟩)
    have h : ∀ᶠ s in 𝓝 (0:ℝ), 0 < x.1.val+s :=
      (continuous_const.add continuous_id).continuousAt.eventually
        (lt_mem_nhds (by simpa using hp : 0 < x.1.val + (0:ℝ)))
    exact (h.mono fun _ h => h.le).filter_mono nhdsWithin_le_nhds
  filter_upwards [hl,hu.filter_mono nhdsWithin_le_nhds] with s h₁ h₂
  exact ⟨⟨h₁,h₂⟩,by simp [shift,hT ⟨h₁,h₂⟩]⟩

theorem frame_dt {Y : X.Points → ℝ} {p : ℝ → ℝ} {d : ℝ}
    (hd : HasDerivAt p d 0)
    (he : ∀ᶠ s in 𝓝[X.frame.side x] (0:ℝ), Y (X.shift x s) = p s) :
    X.frame.dt Y x = d := by
  have hu : UniqueDiffWithinAt ℝ (X.frame.side x) 0 := by
    unfold Regularity.Frame.side
    split
    · exact uniqueDiffWithinAt_Ici _
    exact uniqueDiffWithinAt_Iic _
  have hx : (0:ℝ) ∈ X.frame.side x := by unfold Regularity.Frame.side; split <;> simp
  exact (hd.hasDerivWithinAt.congr_of_eventuallyEq he (he.self_of_nhdsWithin hx)).derivWithin hu

theorem dt_from_extension (hT : Ico 0 T ⊆ X.D)
    (hg : ∀ r ∈ Ico 0 T, g r = Spherical.extend (X.h r))
    (hc : ∀ r ∈ Ico 0 T, ∀ u : Directions n, ContDiffAt ℝ ∞ g.uncurry (r,u.val))
    (ht : x.1.val < T) :
    X.frame.dt X.height x = Space.dt g x.1.val x.2.val := by
  have hd := Space.has_dt ((hc x.1.val ⟨X.times x.1.prop,ht⟩ x.2).differentiableAt (by simp))
  have hd' : HasDerivAt (fun s => g (x.1.val+s) x.2.val) (Space.dt g x.1.val x.2.val) 0 := by
    simpa [Function.comp_def] using! (hd.comp_of_eq 0
      ((hasDerivAt_id' (0:ℝ)).const_add x.1.val) (add_zero _).symm)
  apply frame_dt hd'
  filter_upwards [shift_agrees x ht hT] with s hs
  change X.h (X.shift x s).1.val x.2 = _
  rw [hs.2,hg _ hs.1,extend_dir]

/-- The derivative of the radius tensor at fixed normal. -/
theorem form_time {y v w : Ambient n} {t : ℝ} (hc : ContDiffAt ℝ ∞ g.uncurry (t,y)) :
    HasDerivAt (fun r => Newton.form (g r) y v w) (Newton.form (Space.dt g t) y v w) t := by
  have h₀ := Space.has_dt (hc.differentiableAt (by simp))
  have h₁ := Space.has_dt ((Space.smooth_dx hc).differentiableAt (by simp))
  have h₂ := Space.has_dt ((Space.smooth_dx (Space.smooth_dx hc)).differentiableAt (by simp))
  rw [Space.dt_dx (hc.of_le (by simp))] at h₁
  rw [Space.dt_dx_dx hc] at h₂
  have hd := h₁.clm_apply (hasDerivAt_const _ y)
  have he := (h₂.clm_apply (hasDerivAt_const _ w)).clm_apply (hasDerivAt_const _ v)
  simp only [map_zero,add_zero] at hd he
  exact he.add ((h₀.sub hd).mul_const ⟪v,w⟫)

theorem form_smooth {y v w : Ambient n} {t : ℝ} (hc : ContDiffAt ℝ ∞ g.uncurry (t,y)) :
    ContDiffAt ℝ ∞ (fun r => Newton.form (g r) y v w) t := by
  have h : ContDiffAt ℝ ∞ (fun r => (r,y)) t := contDiffAt_id.prodMk contDiffAt_const
  have h₀ := hc.comp t h
  have h₁ := (Space.smooth_dx hc).comp t h
  have h₂ := (Space.smooth_dx (Space.smooth_dx hc)).comp t h
  exact ((h₂.clm_apply contDiffAt_const).clm_apply contDiffAt_const).add
    ((h₀.sub (h₁.clm_apply contDiffAt_const)).mul contDiffAt_const)

end Path
end Orlicz
