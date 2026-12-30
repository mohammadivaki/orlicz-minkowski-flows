import Orlicz.ChristoffelEvolution
import Orlicz.ForcedSpatial
import Orlicz.NormalizedShortTime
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

open ParabolicCurvature ParabolicCurvature.Evolution Orlicz.Christoffel
variable {f : Profile n} {ϕ : ℝ → ℝ} {a b : ℝ} {η : C(Icc (0:ℝ) T,ℝ)}

theorem scale_data {s : Ambient n → ℝ} {x : Ambient n} (hs : ContDiffAt ℝ 2 s x) (c : ℝ) :
    data (fun y => c * s y) x = scaleJet (data s x) c := by
  rw [data_eq,delta_smul hs,data_eq]
  let d := ParabolicCurvature.Analysis.delta s x
  have he : d.1.1 = 0 := rfl
  change ((x,0,0),0) + c • d = scaleJet (((x,0,0),0) + d) c
  refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) ?_ <;> simp [scaleJet,he]

theorem scale_domain {z : Point n} (hz : z ∈ rootDomain n) {c : ℝ} (hc : 0 < c) :
    scaleJet z c ∈ rootDomain n := by
  refine ⟨hz.1,mul_pos hc hz.2.1,fun v hv => ?_⟩
  change 0 < ⟪v.val,c • z.1.2.2 v.val⟫
  rw [real_inner_smul_right]
  exact mul_pos hc (hz.2.2 v hv)

theorem scale_density {z : Point n} {c : ℝ} (hc : 0 < c)
    {r : Fin n → ℝ} (hr : Radii (scaleJet z c) r) :
    ∃ r', Radii z r' ∧ pk n r = c ^ n * pk n r' := by
  have he := scale_radii hr (inv_pos.mpr hc)
  have hz : scaleJet (scaleJet z c) c⁻¹ = z := by
    simp [scaleJet,inv_smul_smul₀ hc.ne',inv_mul_cancel_left₀ hc.ne']
  rw [hz] at he
  refine ⟨_,he,?_⟩
  rw [← pk_scale]
  congr 1
  funext i
  exact (mul_inv_cancel_left₀ hc.ne' (r i)).symm

theorem data_tangent (s : Ambient n → ℝ) (x : Directions n) :
    ⟪(data s x.val).1.1,(data s x.val).2⟫ = 0 := by
  change ⟪x.val,Short.projection x.val _⟫ = 0
  rw [Short.projection_apply]
  exact Newton.project_normal (norm_dir x) _

def Formula (G : Point n → ℝ) (U : Set (Point n)) (f : Profile n) (ϕ : ℝ → ℝ)
    (a b : ℝ) : Prop :=
  ∀ z : Point n, ‖z.1.1‖ = 1 → ⟪z.1.1,z.2⟫ = 0 → ∀ q : ℝ, shift z q ∈ U →
    z ∈ rootDomain n ∧ Real.exp q * z.1.2.1 ∈ Icc a b ∧
    ∀ r, Radii z r → Real.exp q ^ n * pk n r ≤ b ∧
      G (shift z q) = Paper.radial f z.1.1 * z.1.2.1 * ϕ (Real.exp q * z.1.2.1) *
        (Real.exp q ^ n * pk n r) - z.1.2.1

def Lift.scaled (H : Lift S) (t : ℝ) (x : Ambient n) :=
  Real.exp (S.q t) * H.normalized t x

theorem Lift.admissible (H : Lift S) (E : Formula G U f ϕ a b)
    (t : Icc (0:ℝ) T) (x : Directions n) : data (H.scaled t) x.val ∈ rootDomain n := by
  unfold scaled
  rw [scale_data ((H.normalized_spatial t x).of_le (by simp))]
  exact scale_domain (E (data (H.normalized t) x.val) (norm_dir x) (data_tangent (H.normalized t) x) (S.q t) (H.normalized_equation x t).1).1
    (Real.exp_pos _)

theorem Lift.smooth_scaled (H : Lift S) (t : Icc (0:ℝ) T) :
    Newton.Smooth (H.scaled t) :=
  fun x => contDiffAt_const.mul (H.normalized_spatial t x)

theorem Lift.models (H : Lift S) (E : Formula G U f ϕ a b)
    {M : Surface n} (h₀ : S.d = M.K.innerSupportFun) (hq : S.q 0 = 0) :
    ∃ Y : ℝ → Surface n, Y 0 = M ∧ ∀ t : Icc (0:ℝ) T, ∀ x : Directions n,
      (Y t).h x = H.scaled t x.val ∧ Radii (data (H.scaled t) x.val) ((Y t).radii x) := by
  have he (x : Directions n) : H.scaled 0 x.val = M.h x := by
    rw [scaled,hq,Real.exp_zero,one_mul,H.normalized_value,H.initial,h₀]
    rfl
  have hp (t : ℝ) : ∃ L : Surface n, (t = 0 → L = M) ∧ (t ∈ Icc 0 T →
      ∀ x : Directions n, L.h x = H.scaled t x.val ∧ Radii (data (H.scaled t) x.val) (L.radii x)) := by
    by_cases h : t = 0
    · subst t
      refine ⟨M,fun _ => rfl,fun ht x => ⟨(he x).symm,?_⟩⟩
      have hh := delta_congr (u:=x) ((H.smooth_scaled ⟨0,ht⟩ x).of_le (by simp))
        ((Scalar.support_smooth M x).of_le (by simp)) he
      rw [data_eq,hh,← data_eq]
      exact Scalar.initial_radii M x
    by_cases hm : t ∈ Icc 0 T
    · obtain ⟨L,hL⟩ := Scalar.model (H.smooth_scaled ⟨t,hm⟩) (H.admissible E _)
      exact ⟨L,fun he => (h he).elim,fun _ => hL⟩
    exact ⟨M,fun _ => rfl,fun ht => (hm ht).elim⟩
  choose Y hY using hp
  exact ⟨Y,(hY 0).1 rfl,fun t => (hY t).2 t.prop⟩

theorem Lift.rescale (H : Lift S) (E : Formula G U f ϕ a b)
    {Y : ℝ → Surface n}
    (hv : ∀ t : Icc (0:ℝ) T, ∀ x : Directions n,
      (Y t).h x = H.scaled t x.val ∧ Radii (data (H.scaled t) x.val) ((Y t).radii x))
    (hq : ∀ t : Icc (0:ℝ) T, HasDerivAt S.q (1-η t) t)
    (t : Icc (0:ℝ) T) (x : Directions n) :
    ((Y t).h x ∈ Icc a b ∧ (Y t).σ x ≤ b) ∧
    HasDerivWithinAt (fun r => (Y r).h x) (velocity f ϕ (Y t) (η t) x) (Icc 0 T) t := by
  obtain ⟨hu,hd⟩ := H.normalized_equation x t
  obtain ⟨_,hb,hg⟩ := E (data (H.normalized t) x.val) (norm_dir x)
    (data_tangent (H.normalized t) x) (S.q t) hu
  obtain ⟨hy,hr⟩ := hv t x
  unfold scaled at hr hy
  rw [scale_data ((H.normalized_spatial t x).of_le (by simp))] at hr
  obtain ⟨r,hR,hρ⟩ := scale_density (Real.exp_pos _) hr
  obtain ⟨hσ,he⟩ := hg r hR
  rw [← hρ,(Y t).density] at he hσ
  refine ⟨⟨by rw [hy]; exact hb,hσ⟩,?_⟩
  have hh := ((hq t).exp.hasDerivWithinAt (s:=Icc (0:ℝ) T)).mul hd
  apply (hh.congr (fun z hz => (hv ⟨z,hz⟩ x).1) (hv t x).1).congr_deriv
  rw [he,velocity,hy]
  simp only [data,Short.state,Paper.radial_val]
  ring

end Orlicz.Forced
