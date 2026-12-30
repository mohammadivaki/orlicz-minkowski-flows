import Orlicz.PrincipalTime
import Orlicz.PrincipalMatrix
import Orlicz.PrincipalSmooth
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


theorem SmoothTime.sv (H : X.SmoothTime) :
    X.frame.smooth (X.frame.dt X.height) := by
  let f (z : ℝ) (u : Directions n) := derivWithin (fun t => X.h t u) X.D z
  have he {t T : ℝ} {g : ℝ → Ambient n → ℝ} (ht : t ∈ Ico 0 T) (hT : Ico 0 T ⊆ X.D)
      (hg : ∀ r ∈ Ico 0 T, g r = Spherical.extend (X.h r))
      (hc : ∀ r ∈ Ico 0 T, ∀ u : Directions n, ContDiffAt ℝ ∞ g.uncurry (r,u.val))
      (u : Directions n) : f t u = Space.dt g t u.val := by
    have hu := (uniqueDiffOn_Ico 0 T t ht).mono hT
    have hd := Space.has_dt ((hc t ht u).differentiableAt (by simp))
    have h : HasDerivWithinAt (fun z => X.h z u) (Space.dt g t u.val) X.D t := by
      apply hd.hasDerivWithinAt.congr_of_eventuallyEq
      · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht.2)]
          with z hz hzT
        rw [hg _ ⟨X.times hz,hzT⟩,extend_dir]
      rw [hg _ ht,extend_dir]
    exact h.derivWithin hu
  have h : X.frame.dt X.height = fun x => f x.1.val x.2 := by
    funext y
    obtain ⟨T,ht,hT,g,hg,hc⟩ := H _ y.1.prop
    exact (dt_from_extension hT hg hc ht).trans (he ⟨X.times y.1.prop,ht⟩ hT hg hc y.2).symm
  rw [h]
  apply H.smooth_of_extension
  intro t ht
  obtain ⟨T,ht,hT,g,hg,hc⟩ := H t ht
  exact ⟨T,ht,Space.dt g,fun r hr u => ⟨he hr hT hg hc u,Space.smooth_dt (hc r hr u)⟩⟩

def timeMatrix (x : X.Points) (g : ℝ → Ambient n → ℝ) (s : ℝ) : Sq n :=
  Matrix.of fun i j => Newton.form (g (x.1.val+s)) x.2.val (X.axis x i).val (X.axis x j).val

theorem timeMatrix_initial (hg : ∀ r ∈ Ico 0 T, g r = Spherical.extend (X.h r))
    (ht : x.1.val < T) :
    timeMatrix x g 0 = Matrix.diagonal (X.r x) := by
  unfold timeMatrix
  rw [add_zero,hg _ ⟨X.times x.1.prop,ht⟩]
  exact X.axis_diag x

theorem timeMatrix_smooth (hc : ContDiffAt ℝ ∞ g.uncurry (x.1.val,x.2.val)) :
    SmoothAt (timeMatrix x g) := by
  intro i j
  have h := form_smooth (v := (X.axis x i).val) (w := (X.axis x j).val) hc
  change ContDiffAt ℝ ∞ ((fun r => Newton.form (g r) x.2.val (X.axis x i).val
    (X.axis x j).val) ∘ fun s => x.1.val+s) 0
  exact (show ContDiffAt ℝ ∞ (fun r => Newton.form (g r) x.2.val (X.axis x i).val
    (X.axis x j).val) (x.1.val+0) from by rw [add_zero]; exact h).comp 0
    (contDiffAt_const.add contDiffAt_id)

theorem timeMatrix_first (hT : Ico 0 T ⊆ X.D)
    (hg : ∀ r ∈ Ico 0 T, g r = Spherical.extend (X.h r))
    (hc : ∀ r ∈ Ico 0 T, ∀ u : Directions n, ContDiffAt ℝ ∞ g.uncurry (r,u.val))
    (ht : x.1.val < T) (i : Fin n) :
    first (timeMatrix x g) i i =
      X.frame.H (X.frame.dt X.height) x i + X.frame.dt X.height x := by
  let v := X.axis x i
  have ho := X.axis_normal x i
  have hj := hc _ ⟨X.times x.1.prop,ht⟩ x.2
  have h : HasDerivAt (fun s => timeMatrix x g s i i)
      (Newton.form (Space.dt g x.1.val) x.2.val v.val v.val) 0 := by
    simpa [Function.comp_def,timeMatrix,v] using! (form_time (v := v.val) (w := v.val) hj).comp_of_eq
      0 ((hasDerivAt_id' (0:ℝ)).const_add x.1.val) (add_zero _).symm
  have hs : ContDiffAt ℝ ∞ (Space.dt g x.1.val) x.2.val :=
    (Space.smooth_dt hj).comp (f := fun z => (x.1.val,z)) _
      (contDiffAt_const.prodMk contDiffAt_id)
  have he : (fun s => X.frame.dt X.height (X.frame.γ x i s)) =
      fun s => Space.dt g x.1.val (circle x.2 v ho s).val :=
    funext fun s => dt_from_extension (x := X.frame.γ x i s) hT hg hc ht
  have hr := Paper.radius_eq (WeakLimit.hasRadius_ambient x.2 v ho hs)
  change deriv (fun s => timeMatrix x g s i i) 0 =
    deriv (deriv (fun s => X.frame.dt X.height (X.frame.γ x i s))) 0 + _
  rw [h.deriv,he,dt_from_extension hT hg hc ht]
  apply Eq.trans _ hr.symm
  rw [Newton.form,WeakLimit.radius,real_inner_self_eq_norm_sq,norm_dir,one_pow]
  ring

theorem SmoothTime.detTime (H : X.SmoothTime) (x : X.Points) :
    X.frame.dt X.det x =
      X.det x * ∑ i, κ X.r x i * (X.frame.H (X.frame.dt X.height) x i + X.frame.dt X.height x) := by
  obtain ⟨T,ht,hT,g,hg,hc⟩ := H _ x.1.prop
  have hd := Principal.determinant_time (timeMatrix_smooth (x := x)
    (hc _ ⟨X.times x.1.prop,ht⟩ x.2)) ((X.M x.1.val).principal x.2).1
      (timeMatrix_initial (x := x) hg ht)
  have he : (timeMatrix x g 0).det = X.det x := by
    rw [timeMatrix_initial hg ht,Matrix.det_diagonal,← pk_top]
    exact (X.M x.1.val).density x.2
  simp only [he,timeMatrix_first hT hg hc ht] at hd
  apply frame_dt hd
  filter_upwards [shift_agrees x ht hT] with s hs
  change (X.M (X.shift x s).1.val).σ x.2 = _
  unfold timeMatrix
  rw [hs.2,hg _ hs.1]
  exact ((X.M (x.1.val+s)).matrix_values x.2 _ (X.axis_frame x)).1.symm

theorem SmoothTime.normTime (H : X.SmoothTime) (x : X.Points) :
    X.frame.dt (W X.r) x =
      -2 * ∑ i, (κ X.r x i)^3 * (X.frame.H (X.frame.dt X.height) x i + X.frame.dt X.height x) := by
  obtain ⟨T,ht,hT,g,hg,hc⟩ := H _ x.1.prop
  have hd := Principal.squared_time (timeMatrix_smooth (x := x)
    (hc _ ⟨X.times x.1.prop,ht⟩ x.2)) ((X.M x.1.val).principal x.2).1
      (timeMatrix_initial (x := x) hg ht)
  simp only [timeMatrix_first hT hg hc ht] at hd
  apply frame_dt hd
  filter_upwards [shift_agrees x ht hT] with s hs
  change (∑ i, (((X.M (X.shift x s).1.val).radii x.2 i)⁻¹)^2) =
    ∑ i, ∑ j, ((timeMatrix x g s)⁻¹ i j)^2
  unfold timeMatrix
  rw [hs.2,hg _ hs.1]
  exact ((X.M (x.1.val+s)).matrix_values x.2 _ (X.axis_frame x)).2.symm

end Path
end Orlicz
