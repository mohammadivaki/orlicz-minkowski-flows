import Orlicz.PrincipalRadiusCoordinates
import Orlicz.PrincipalRadiusExtension

/-! # The time derivative of each coordinate of the position vector -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical ChristoffelMinkowski.Homotopy

namespace Orlicz.Path
variable {n : ℕ} {X : Path n} {T : ℝ} {g : ℝ → Ambient n → ℝ}

private def coord (g : ℝ → Ambient n → ℝ) (w : Ambient n) (r : ℝ) (z : Ambient n) :=
  Space.dx g r z w

private theorem coord_smooth {r : ℝ} {z : Ambient n} (w : Ambient n)
    (hc : ContDiffAt ℝ ∞ g.uncurry (r,z)) : ContDiffAt ℝ ∞ (coord g w).uncurry (r,z) :=
  (Space.smooth_dx hc).clm_apply contDiffAt_const

private theorem coord_time {r : ℝ} {z : Ambient n} (w : Ambient n)
    (hc : ContDiffAt ℝ ∞ g.uncurry (r,z)) :
    Space.dt (coord g w) r z = fderiv ℝ (Space.dt g r) z w := by
  have hd := Space.has_dt (g := coord g w)
    ((coord_smooth w hc).differentiableAt (by simp))
  have he := (Space.has_dt (g := Space.dx g)
    ((Space.smooth_dx hc).differentiableAt (by simp))).clm_apply (hasDerivAt_const r w)
  rw [Space.dt_dx (hc.of_le (by simp)), map_zero, add_zero] at he
  exact hd.unique he

private theorem coord_eq (w : Ambient n)
    (hg : ∀ r ∈ Ico 0 T, g r = Spherical.extend (X.h r))
    (y : X.Points) (hy : y.1.val < T) :
    X.component w y = coord g w y.1.val y.2.val := by
  unfold component coord Space.dx
  rw [hg _ ⟨X.times y.1.prop,hy⟩]

theorem component_smooth (hs : X.SmoothTime) (w : Ambient n) :
    X.frame.smooth (X.component w) := by
  apply smooth_of_extension
  intro t ht
  obtain ⟨T, ht', hD, g, hg, hc⟩ := hs t ht
  exact ⟨T, ht', hD, coord g w, coord_eq w hg,
    fun r hr u => coord_smooth w (hc r hr u)⟩

theorem component_time_normal (X : Path n) (x : X.Points) :
    X.frame.dt (X.component x.2.val) x = X.frame.dt X.height x := by
  have he : (fun z => X.component x.2.val (X.shift x z)) =
      (fun z => X.height (X.shift x z)) := by
    funext z
    exact X.component_normal (X.shift x z)
  unfold Regularity.Frame.dt
  exact congrArg (fun F => derivWithin F (X.frame.side x) 0) he

theorem component_time_axis (hs : X.SmoothTime) (x : X.Points) (i : Fin n) :
    X.frame.dt (X.component (X.axis x i).val) x = X.frame.G (X.frame.dt X.height) x i := by
  obtain ⟨T, ht, hD, g, hg, hc⟩ := hs _ x.1.prop
  have h : x.1.val ∈ Ico 0 T := ⟨X.times x.1.prop, ht⟩
  let c := circle x.2 (X.axis x i) (X.axis_normal x i)
  have he : (fun z => X.frame.dt X.height (X.geodesic x i z)) =
      fun z => Space.dt g x.1.val (c z).val := by
    funext z
    exact dt_height_extension (X.geodesic x i z) ht hD hg (hc _ h (c z))
  have hd : HasDerivAt (fun z => (c z).val) (X.axis x i).val 0 := by
    simpa using! (((Real.hasDerivAt_cos 0).smul_const x.2.val).add
      ((Real.hasDerivAt_sin 0).smul_const (X.axis x i).val))
  have hder : ContDiffAt ℝ ∞ (Space.dt g x.1.val) (c 0).val :=
    (Space.smooth_dt (hc _ h (c 0))).comp (f := fun z => (x.1.val,z)) _
      (contDiffAt_const.prodMk contDiffAt_id)
  have h₀ : c 0 = x.2 := by ext; simp [c, circle]
  have h' := (hder.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
    (f := fun z => (c z).val) 0 hd
  rw [dt_of_extension x ht hD (coord_eq _ hg) (coord_smooth _ (hc _ h x.2)),
    coord_time _ (hc _ h x.2)]
  change _ = deriv (fun z => X.frame.dt X.height (X.geodesic x i z)) 0
  rw [he]
  simpa only [Function.comp_def,h₀] using! h'.deriv.symm

end Orlicz.Path
