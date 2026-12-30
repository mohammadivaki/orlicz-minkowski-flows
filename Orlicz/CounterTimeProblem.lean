import Orlicz.CounterTimeSymmetry
import ParabolicCurvature.Analysis.Response

/-! # The finite response on a stationary solution -/

noncomputable section

open Set Metric Filter Topology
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

variable {α : ℝ≥0} {T : ℝ} {n : ℕ}

open ParabolicCurvature ParabolicCurvature.Evolution

theorem delta_zero (x : Ambient n) :
    delta (fun _ => (0 : ℝ)) x = 0 := by
  have hh : jet (fun _ : Ambient n => (0 : ℝ)) x = 0 := by simp [jet]
  rw [Analysis.delta,hh,map_zero]

theorem stationary_problem {s : Ambient n → ℝ} {G : Point n → ℝ}
    {U : Set (Point n)} {W : Solver n α T}
    (hα : 0 < α) (hα₁ : α < 1) (hT : 0 < T) (hT₁ : T ≤ 1)
    (ho : IsOpen U) (hg : ContDiffOn ℝ ∞ G U)
    (hs : Newton.Smooth s) (hi : ∀ x : Directions n, data s x.val ∈ U)
    (he : Elliptic (rate G s)) (hz₀ : ∀ x : Directions n, G (data s x.val) = 0)
    (hW : LinearSolves (rate G s) W) :
    ∃ D : Problem α T G U s, D.W = W := by
  have h (x : Directions n) : ContDiffAt ℝ ∞ G (data s x.val) :=
    hg.contDiffAt (ho.mem_nhds (hi x))
  have hd : SmoothRate (rate G s) :=
    fun x => ((h x).fderiv_right (m:=∞) (by simp)).comp x.val (data_cd hs x)
  have hf : Newton.Smooth (Analysis.speed G s) :=
    fun x => (h x).comp x.val (data_cd hs x)
  let A := Set.range (fun x : Directions n => data s x.val)
  have hA : IsCompact A := isCompact_range (continuous_iff_continuousAt.mpr fun x =>
    (data_cd hs x).continuousAt.comp (f:=Subtype.val) continuous_subtypeVal.continuousAt)
  obtain ⟨r,hr,hU⟩ := hA.exists_cthickening_subset_open ho (Set.range_subset_iff.mpr hi)
  obtain ⟨F,hF,hc,hg'⟩ := extend_smooth G (hA.cthickening (r:=r)) ho hU hg
  obtain ⟨M,hM,ht⟩ := static_smooth hα hα₁.le (data_cd hs)
  let K := ‖W‖ + 1
  have hK : 0 < K := by unfold K; positivity
  obtain ⟨L,hL,hP⟩ := post_exists hF hc hM.le
  obtain ⟨R,ε,hR,hε,hsc⟩ := Contraction.scales_exist hK hL hr
  obtain ⟨Z,hz,hZ⟩ := ht T
  obtain ⟨P,hp⟩ := hP α (Cyl (Directions n) T) inferInstance
  have hz' (p) : Z p ∈ A := ⟨p.val.space,(hz p).symm⟩
  have hw : ‖W‖ ≤ K := le_add_of_nonneg_right zero_le_one
  refine ⟨⟨hα,hα₁,hd,he,hs,hf,hT,hT₁,R,K,L,ε,Z,W,P,0,hz,hW,
    hp.frozen hw hZ,hsc,(by simpa using hε.le),?_,?_,?_,?_⟩,rfl⟩
  · intro x t
    rw [HolderSpace.zero_apply,← delta_zero (n:=n) x.val]
    apply delta_congr contDiffAt_const (contDiffAt_const.mul ((hf x).of_le (by simp)))
    intro y
    rw [Analysis.speed,hz₀,mul_zero]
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

variable {ε x y : ℝ} {G : Point 2 → ℝ}

theorem rate_elliptic (hε : Small ε) (hx : x ∈ Icc 0 R)
    (A : Scalar.Operator (f ε) (fun _ => 1) G) (y : ℝ) :
    Elliptic (rate G (base ε (x,y))) :=
  fun u v hv => A.elliptic _ (base_inside hε hx y u) v hv

theorem plateau_problem {W : Solver 2 α T}
    (hα : 0 < α) (hα₁ : α < 1) (hT : 0 < T) (hT₁ : T ≤ 1)
    (hε : Small ε) (hx : x ∈ Icc 0 R)
    (A : Scalar.Operator (f ε) (fun _ => 1) G)
    (hW : LinearSolves (rate G (base ε (x,y))) W) :
    ∃ D : Problem α T G (rootDomain 2) (base ε (x,y)), D.W = W := by
  apply stationary_problem hα hα₁ hT hT₁ (rootDomain_open 2) A.smooth (base_smooth _ _)
    (base_inside hε hx _) (rate_elliptic hε hx A _) _ hW
  intro u
  rw [base_speed hε hx A,sub_self,mul_zero]

end Orlicz.Counter.Time
