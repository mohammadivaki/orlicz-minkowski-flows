import Orlicz.CounterCapsArea
import ChristoffelMinkowski.ZhangTraceRotate

/-! # The two entries of the Volterra kernel -/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace Orlicz.Counter

set_option maxHeartbeats 600000
set_option synthInstance.maxSize 1024

abbrev CapKernel := ℝ × ℝ × ℝ → Fin 2 → ℝ
abbrev Weight := Param × Plane → ℝ

def entry (m : Weight) (p : Param) (t : ℝ) :=
  angular (fun z => m (p,z)) t

def row (m n : Weight) : CapKernel :=
  fun q => ![entry m (q.1,q.2.1) q.2.2,entry n (q.1,q.2.1) q.2.2]

theorem entry_diag (m : Weight) (p : Param) : entry m p 0 = 2*Real.pi * m (p,0) := by
  simp only [entry,angular,mul_zero,Real.sqrt_zero,zero_smul,integral_const,circle_area,smul_eq_mul]

theorem entry_cont (m : Weight) (hm : Continuous m) (p : Param) :
    Continuous (entry m p) := by
  simpa only [Measure.restrict_univ] using!
    (continuous_parametric_integral_of_continuous (μ := area 1)
      (f := fun t u => m (p, Real.sqrt (2*t) • u.val)) (by
        change Continuous (fun q : ℝ × Directions 1 => m (p,Real.sqrt (2*q.1) • q.2.val))
        exact hm.comp (continuous_const.prodMk (by fun_prop))) isCompact_univ)

theorem row_integral {m n : Weight} (hm : Continuous m) (hn : Continuous n) (p : Param)
    {F : ℝ → Fin 2 → ℝ} (h : Continuous F) :
    (∫ s in (0:ℝ)..p.1, row m n (p.1,p.2,p.1-s) ⬝ᵥ F s) =
      (∫ s in (0:ℝ)..p.1, entry m p (p.1-s) * F s 0) +
      (∫ s in (0:ℝ)..p.1, entry n p (p.1-s) * F s 1) := by
  have hc : Continuous (fun s => entry m p (p.1-s) * F s 0) :=
    ((entry_cont m hm p).comp (continuous_const.sub continuous_id)).mul
      ((continuous_apply _).comp h)
  have hd : Continuous (fun s => entry n p (p.1-s) * F s 1) :=
    ((entry_cont n hn p).comp (continuous_const.sub continuous_id)).mul
      ((continuous_apply _).comp h)
  rw [← intervalIntegral.integral_add (hc.intervalIntegrable _ _) (hd.intervalIntegrable _ _)]
  simp [row,dotProduct,Fin.sum_univ_two]

theorem W_caps (ε : ℝ) (p : Param) {F : ℝ → Fin 2 → ℝ} (h : Continuous F) :
    W ε F p.1 p.2 =
      (∫ u, g ε u * F (p.1-deficit ε p.1 p.2 u) 0 ∂area 2) +
      (∫ u, g ε (opposite u) * F (p.1-deficit ε p.1 p.2 u) 1 ∂area 2) := by
  have hc : Continuous (fun u => g ε u * F (Hp ε p.1 p.2 u - 1 - R) 0) :=
    (g ε).continuous.mul (((continuous_apply _).comp h).comp
      (((Hp ε p.1 p.2).continuous.sub continuous_const).sub continuous_const))
  have hd : Continuous (fun u => g ε u * F (1 - R - Hp ε p.1 p.2 u) 1) :=
    (g ε).continuous.mul (((continuous_apply _).comp h).comp
      (continuous_const.sub (Hp ε p.1 p.2).continuous))
  unfold W J
  simp only [mul_add]
  rw [integral_add (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hd.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  refine congrArg₂ (·+·) ?_ ?_
  · apply integral_congr_ae
    filter_upwards with u
    rw [Hp_upper,show 1+(R+p.1)-deficit ε p.1 p.2 u-1-R = p.1-deficit ε p.1 p.2 u by ring]
  · let Q := LinearIsometryEquiv.neg ℝ (E := Ambient 2)
    rw [← (Newton.sphereIso_preserving Q).integral_comp (Newton.sphereIso Q).measurableEmbedding
      (fun u => g ε u * F (1-R-Hp ε p.1 p.2 u) 1)]
    apply integral_congr_ae
    filter_upwards with u
    change g ε (opposite u) * F (1-R-Hp ε p.1 p.2 (opposite u)) 1 = _
    rw [Hp_lower,show 1-R-(1-(R+p.1)+deficit ε p.1 p.2 u) = p.1-deficit ε p.1 p.2 u by ring]

def diagonal (ε : ℝ) (p : Param) : Fin 2 → ℝ :=
  ![2*Real.pi*(1+2*ε*Real.sin p.2)/Real.sqrt (factor ε p),
    2*Real.pi*(1-2*ε*Real.sin p.2)/Real.sqrt (factor ε p)]

def Represents (ε : ℝ) (K : CapKernel) :=
  ∀ᶠ p in 𝓝 (0 : Param), 0 ≤ p.1 → ∀ F : ℝ → Fin 2 → ℝ, Continuous F →
    (∀ s ≤ 0, F s = 0) →
      W ε F p.1 p.2 = ∫ s in (0:ℝ)..p.1, K (p.1,p.2,p.1-s) ⬝ᵥ F s

namespace Chart

variable {ε : ℝ} (C : Chart ε)

theorem entry_representation (hε : Small ε) {m : Weight} (hm : ContDiff ℝ ∞ m)
    {b : Ambient 2 → ℝ} (he : ∀ᶠ q in 𝓝 (0 : Param × Plane), m q = C.jac q * b (C.ψ q)) :
    ∀ᶠ p in 𝓝 (0 : Param), 0 ≤ p.1 → ∀ F : ℝ → ℝ, Continuous F →
      (∀ s ≤ 0, F s = 0) →
      (∫ u : Directions 2, b u.val * F (p.1-deficit ε p.1 p.2 u) ∂area 2) =
        ∫ s in (0:ℝ)..p.1, entry m p (p.1-s) * F s := by
  filter_upwards [disk_near he,C.area_chart hε] with p hp ha hx F hF hz
  rw [ha hx b F hz]
  refine Eq.trans ?_ (polar (m := fun z => m (p,z))
    (hm.continuous.comp (continuous_const.prodMk continuous_id)) hF hz hx)
  apply setIntegral_congr_fun measurableSet_closedBall
  intro z hz
  simp only [hp z hz]

end Chart

end Orlicz.Counter
