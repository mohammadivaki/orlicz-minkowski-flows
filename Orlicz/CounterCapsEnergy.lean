import Orlicz.CounterCapsSpeed
import Orlicz.CounterChartPairing
import Orlicz.Gradient
import Orlicz.EvenFlow

/-! # The constant term in the energy of the translates -/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace Orlicz.Counter

set_option maxHeartbeats 600000
set_option synthInstance.maxSize 1024

variable {ε x y : ℝ} {M : Surface 2} {F : ℝ → Fin 2 → ℝ}

theorem Hp_range (hε : Small ε) (hx : 0 ≤ x) (y : ℝ) :
    range (Hp ε x y) = Icc (1-(R+x)) (1+(R+x)) := by
  refine Set.Subset.antisymm (range_subset_iff.mpr (Hp_bounds hε hx y)) ?_
  intro s hs
  have hr : 0 < R + x := by unfold R; linarith
  have hc : (s-1)/(R+x) ∈ Icc (-1:ℝ) 1 :=
    ⟨(le_div_iff₀ hr).mpr (by linarith [hs.1]),(div_le_iff₀ hr).mpr (by linarith [hs.2])⟩
  let z := Real.arccos ((s-1)/(R+x))
  let u : Directions 2 := ⟨e (y+z),by simp [norm_e]⟩
  have he : ⟪e y,u.val⟫ = (s-1)/(R+x) := by
    rw [show (s-1)/(R+x) = Real.cos z from (Real.cos_arccos hc.1 hc.2).symm]
    conv_rhs => rw [show z = y + z - y by ring,Real.cos_sub]
    simp [coordinates,u,e,mul_comm]
  refine ⟨u,?_⟩
  have hu : cubic u.val = 0 := by simp [cubic,u,e]
  rw [Hp_upper,deficit,he,hu]
  field_simp
  ring

def densityMeasure (ε : ℝ) :=
  (area 2).withDensity (fun u => ENNReal.ofReal (g ε u))

theorem density_datum (hε : Small ε) : Datum (f ε) (densityMeasure ε) := by
  refine ⟨f_smooth hε,f_pos hε,?_⟩
  simp [densityMeasure,f_apply hε]

theorem J_zero (h : Perturbation F) {s : ℝ} (hs : s ∈ Icc (1-R) (1+R)) : J F s = 0 := by
  simp [J,h.vanish (s-1-R) (by linarith [hs.2]),h.vanish (1-R-s) (by linarith [hs.1])]

theorem fromOne_identity (h : Perturbation F) {s : ℝ} (hs : s ∈ Icc (1/2:ℝ) (3/2)) :
    fromOne (speed F) s = s - 1 + J F s := by
  have hc : Set.uIcc (1:ℝ) s ⊆ Icc (1/2:ℝ) (3/2) :=
    Set.uIcc_subset_Icc (by norm_num) hs
  have hh (t) (ht : t ∈ Set.uIcc (1:ℝ) s) :
      HasDerivAt (fun r => r + J F r) (1/speed F t) t := by
    rw [speed_identity F (hc ht)]
    exact (hasDerivAt_id' t).add (((J_smooth h.smooth).differentiable (by simp)) t).hasDerivAt
  have hi : IntervalIntegrable (fun t => 1/speed F t) volume 1 s := by
    apply ContinuousOn.intervalIntegrable
    exact (speed_smooth h).inv_cont.mono (fun _ ht => lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (hc ht).1)
  rw [fromOne,intervalIntegral.integral_eq_sub_of_hasDerivAt hh hi,
      J_zero h (by norm_num [R] : (1:ℝ) ∈ Icc (1-R) (1+R))]
  ring

def supportMoment (ε : ℝ) : ℝ := ∫ u, g ε u * H ε u ∂area 2

def referenceEnergy (ε : ℝ) : ℝ :=
  supportMoment ε / 3 - (supportMoment ε - ∫ u, g ε u ∂area 2)

private theorem int_sphere {v : Directions 2 → ℝ} (hv : Continuous v) :
    Integrable v (area 2) :=
  hv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem supportMoment_translate (hε : Small ε) (x y : ℝ) :
    (∫ u, g ε u * Hp ε x y u ∂area 2) = supportMoment ε := by
  let a := (R+x) • e y
  have he (u) : g ε u * Hp ε x y u = g ε u * H ε u + g ε u * ⟪a,u.val⟫ :=
    mul_add _ _ _
  simp_rw [he]
  have hi : Continuous (fun u : Directions 2 => ⟪a,u.val⟫) :=
    continuous_const.inner continuous_subtypeVal
  rw [integral_add (f:=fun u => g ε u * H ε u) (g:=fun u => g ε u * ⟪a,u.val⟫)
    (int_sphere ((g ε).continuous.mul (H ε).continuous))
    (int_sphere ((g ε).continuous.mul hi)), Time.Chart.first_moment hε,add_zero]
  rfl

theorem volume_translate (hε : Small ε) (hh : M.h = Hp ε x y) (hg : M.σ = g ε) :
    vol M.K = supportMoment ε / 3 := by
  have ht := support_integral M.K
  change (∫ u, M.h u ∂ConvexBody.areaMeasure 2 M.K) = ((2:ℕ)+1:ℝ) * vol M.K at ht
  rw [M.integrate,hg,hh,supportMoment_translate hε] at ht
  norm_num at ht
  linarith

theorem entropy_translate (hε : Small ε) (hx : x ∈ Icc 0 R) (h : Perturbation F)
    (hh : M.h = Hp ε x y) :
    entropy (densityMeasure ε) (fromOne (speed F)) M =
      supportMoment ε - (∫ u, g ε u ∂area 2) + W ε F x y := by
  rw [entropy,(density_datum hε).integrate,hh]
  have he (u : Directions 2) :
      1 / f ε u * fromOne (speed F) (Hp ε x y u) =
      (g ε u * Hp ε x y u - g ε u) + g ε u * J F (Hp ε x y u) := by
    have hu := Hp_bounds hε hx.1 y u
    have hi : Hp ε x y u ∈ Icc (1/2:ℝ) (3/2) := by
      unfold R at hx hu
      constructor <;> linarith [hx.2,hu.1,hu.2]
    rw [f_apply hε,one_div,one_div,inv_inv,fromOne_identity h hi]
    ring
  simp_rw [he]
  have hg := (g ε).continuous
  have h₁ := (Hp ε x y).continuous
  have h₂ := (J_smooth h.smooth).continuous.comp h₁
  rw [integral_add (f:=fun u => g ε u * Hp ε x y u - g ε u)
    (g:=fun u => g ε u * J F (Hp ε x y u))
    (int_sphere ((hg.mul h₁).sub hg)) (int_sphere (hg.mul h₂)),
    integral_sub (f:=fun u => g ε u * Hp ε x y u) (g:=fun u => g ε u)
      (int_sphere (hg.mul h₁)) (int_sphere hg),supportMoment_translate hε]
  rfl

theorem energy_translate (hε : Small ε) (hx : x ∈ Icc 0 R) (h : Perturbation F)
    (hh : M.h = Hp ε x y) (hg : M.σ = g ε) :
    Path.energy (densityMeasure ε) (fromOne (speed F)) M = referenceEnergy ε - W ε F x y := by
  rw [Path.energy,volume_translate hε hh hg,entropy_translate hε hx h hh,referenceEnergy]
  ring

theorem W_stationary (hε : Small ε) (h : Perturbation F) (y : ℝ) : W ε F 0 y = 0 := by
  have he (u) : J F (Hp ε 0 y u) = 0 :=
    J_zero h (by simpa only [add_zero] using Hp_bounds hε (le_refl 0) y u)
  simp [W,he]

theorem stationary_energy (hε : Small ε) (h : Perturbation F) (y : ℝ) :
    ∃ M : Surface 2, M.h = Hp ε 0 y ∧ M.σ = g ε ∧ Stationary (f ε) (speed F) M 1 ∧
      Path.energy (densityMeasure ε) (fromOne (speed F)) M = referenceEnergy ε := by
  obtain ⟨M,hh,hg,hs⟩ := stationary hε h y
  refine ⟨M,hh,hg,hs,?_⟩
  rw [energy_translate hε (by norm_num [R]) h hh hg,W_stationary hε h,sub_zero]

end Orlicz.Counter
