import Orlicz.CounterChartWeight
import Orlicz.CounterChartDerivative
import Orlicz.Area
import PaperLib.Geometry.Convex.MixedVolume.MinkowskiPolytope

/-! # Orthogonality of the positive and translation modes -/

noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff NNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical ChristoffelMinkowski.Short
open TauCeti TauCeti.ParabolicSpaceTime
open ParabolicCurvature.Analysis

namespace Orlicz.Counter.Time

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000

attribute [local instance] derivativesGroup derivativesSpace bilinearGroup bilinearSpace
  dualGroup dualSpace derivativesFinite

variable {α : ℝ≥0} {ε : ℝ} {p : ℝ × ℝ} {b : Space 2 α} {w : Ambient 2 → ℝ}

namespace Chart

structure Good (ε : ℝ) (p : ℝ × ℝ) : Prop where
  hp : ∀ u, 0 < Hp ε p.1 p.2 u
  det : (Gram ε p).det ≠ 0
  mass_ne : mass ε p ≠ 0

theorem mass_pos (hε : Small ε) (hh : ∀ u, 0 < Hp ε p.1 p.2 u) : 0 < mass ε p := by
  let z : Directions 2 := ⟨EuclideanSpace.single 0 1,by simp⟩
  exact ((g ε).continuous.mul (Hp ε p.1 p.2).continuous).integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (x:=z) (HasCompactSupport.of_compactSpace _)
    (fun u => (mul_pos (g_pos hε u) (hh u)).le) (mul_pos (g_pos hε z) (hh z)).ne'

theorem good_origin (hε : Small ε) : Good ε 0 :=
  ⟨Hp_zero_pos hε,(Gram_zero_det hε).ne',(mass_pos hε (p:=0) (Hp_zero_pos hε)).ne'⟩

theorem Good.near (h : Good ε p) :
    ∀ᶠ z : ℝ × ℝ × ℝ in 𝓝 (ε,p), Good z.1 z.2 := by
  obtain ⟨D,hD,hz,hd⟩ := gram_domain (z:=(ε,p)) h.hp
  have hc := Vol.det_smooth (B:=fun z : ℝ × ℝ × ℝ => Gram z.1 z.2) (Gram_smooth h.hp)
  filter_upwards [hD.mem_nhds hz,
    hc.continuousAt.eventually (eventually_ne_nhds h.det),
    (mass_smooth.continuous.tendsto (ε,p)).eventually (eventually_ne_nhds h.mass_ne)]
    with z h₁ h₂ h₃
  exact ⟨hd z h₁,h₂,h₃⟩

theorem Good.near_p (h : Good ε p) : ∀ᶠ q in 𝓝 p, Good ε q :=
  ((continuous_const.prodMk continuous_id).tendsto (f:=fun q => (ε,q)) p).eventually h.near

theorem first_moment (hε : Small ε) (a : Ambient 2) :
    ∫ u, g ε u * ⟪a,u.val⟫ ∂area 2 = 0 := by
  obtain ⟨M,_,hg⟩ := surface hε (show (0:ℝ) ∈ Icc 0 R from ⟨le_rfl,by norm_num [R]⟩) 0
  rw [← hg,← M.integrate (fun u => ⟪a,u.val⟫)]
  exact ConvexBody.integral_inner_areaMeasure_eq_zero 2 M.K a

theorem mean_apply (ε : ℝ) (b : Space 2 α) :
    mean α ε b = ∫ u, g ε u * value α b u ∂area 2 := rfl

theorem positive_apply (ε : ℝ) (p : ℝ × ℝ) (b : Space 2 α) :
    positive α ε p b = (mass ε p)⁻¹ * mean α ε b := rfl

theorem moment_apply (ha : 0 < α) (ha' : α ≤ 1) (h : Good ε p) (b : Space 2 α)
    (i : Fin 2) :
    moment α ε p i b = ∫ u, Counter.weight ε p u * ⟪basis p i,u.val⟫ * value α b u ∂area 2 := by
  rw [moment,pairing_apply]
  apply integral_congr_ae
  filter_upwards with u
  rw [mul_apply,ratio_apply h.hp,value_rep (dir_rep ha ha' p i)]

theorem positive_lift (ha : 0 < α) (ha' : α ≤ 1) (h : Good ε p) :
    positive α ε p (lift α ε p) = 1 := by
  rw [positive_apply,mean_apply,value_lift ha ha']
  exact inv_mul_cancel₀ h.mass_ne

theorem positive_dir (ha : 0 < α) (ha' : α ≤ 1) (hε : Small ε)
    (p : ℝ × ℝ) (i : Fin 2) :
    positive α ε p (dir α p i) = 0 := by
  rw [positive_apply,mean_apply]
  simp_rw [value_rep (dir_rep ha ha' p i),first_moment hε,mul_zero]

theorem positive_dirs (ha : 0 < α) (ha' : α ≤ 1) (hε : Small ε)
    (p q : ℝ × ℝ) :
    positive α ε p (dirs α p q) = 0 := by
  rw [dirs_apply,map_add,map_smul,map_smul,positive_dir ha ha' hε,positive_dir ha ha' hε,
    smul_zero,smul_zero,add_zero]

theorem moment_lift (ha : 0 < α) (ha' : α ≤ 1) (hε : Small ε) (h : Good ε p)
    (i : Fin 2) : moment α ε p i (lift α ε p) = 0 := by
  rw [moment_apply ha ha' h,value_lift ha ha',← first_moment hε (basis p i)]
  apply integral_congr_ae
  filter_upwards with u
  rw [Counter.weight,mul_right_comm,div_mul_cancel₀ _ (h.hp u).ne']

theorem moment_dir (ha : 0 < α) (ha' : α ≤ 1) (h : Good ε p)
    (i j : Fin 2) : moment α ε p i (dir α p j) = Gram ε p i j := by
  rw [moment_apply ha ha' h]
  simp_rw [value_rep (dir_rep ha ha' p j)]
  rfl

end Chart

end Orlicz.Counter.Time
