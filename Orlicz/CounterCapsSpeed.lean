import Orlicz.CounterCapsSurface
import Orlicz.CounterCapsCutoff

/-! # The speed on the positive half-line and the stationary translates -/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace Orlicz.Counter

set_option maxHeartbeats 600000
set_option synthInstance.maxSize 1024

variable {ε x y : ℝ} {F : ℝ → Fin 2 → ℝ}

def window (s : ℝ) :=
  Real.smoothTransition (4*s-1) * Real.smoothTransition (4-2*s)

theorem window_smooth : ContDiff ℝ ∞ window :=
  (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id)))

theorem window_bounds (s : ℝ) : window s ∈ Icc (0:ℝ) 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    (mul_le_of_le_one_left (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)).trans
      (Real.smoothTransition.le_one _)⟩

theorem window_one {s : ℝ} (hs : s ∈ Icc (1/2:ℝ) (3/2)) : window s = 1 := by
  rw [window, Real.smoothTransition.one_of_one_le (by linarith [hs.1] : 1 ≤ 4*s-1),
    Real.smoothTransition.one_of_one_le (by linarith [hs.2] : 1 ≤ 4-2*s),one_mul]

def reciprocal (F : ℝ → Fin 2 → ℝ) (s : ℝ) :=
  window s * (1 + deriv (J F) s) + (1-window s)*s^3

def speed (F : ℝ → Fin 2 → ℝ) (s : ℝ) := 1 / reciprocal F s

structure Perturbation (F : ℝ → Fin 2 → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ F
  vanish : ∀ s ≤ 0, F s = 0
  small : ∀ s, |deriv (J F) s| < 1 / 2

theorem reciprocal_pos (h : Perturbation F) {s : ℝ} (hs : 0 < s) : 0 < reciprocal F s := by
  have hd : 0 < 1+deriv (J F) s := by linarith [(abs_lt.mp (h.small s)).1]
  rcases (window_bounds s).1.eq_or_lt with he|he
  · rw [reciprocal, ← he,zero_mul,zero_add,sub_zero,one_mul]
    exact pow_pos hs _
  · exact add_pos_of_pos_of_nonneg (mul_pos he hd)
      (mul_nonneg (sub_nonneg.mpr (window_bounds s).2) (pow_pos hs _).le)

theorem speed_smooth (h : Perturbation F) : Speed (speed F) := by
  have hc : ContDiff ℝ ∞ (reciprocal F) :=
    (window_smooth.mul (contDiff_const.add
      (contDiff_infty_iff_deriv.mp (J_smooth h.smooth)).2)).add
        ((contDiff_const.sub window_smooth).mul (contDiff_id.pow _))
  exact ⟨contDiffOn_const.div hc.contDiffOn (fun s hs => (reciprocal_pos h hs).ne'),
    fun _ hs => one_div_pos.mpr (reciprocal_pos h hs)⟩

theorem speed_identity (F : ℝ → Fin 2 → ℝ) {s : ℝ} (hs : s ∈ Icc (1/2:ℝ) (3/2)) :
    1 / speed F s = 1 + deriv (J F) s := by
  rw [speed,one_div,one_div,inv_inv,reciprocal,window_one hs,one_mul,sub_self,zero_mul,add_zero]

theorem speed_one (h : Perturbation F) {s : ℝ} (hs : s ∈ Icc (1-R) (1+R)) :
    speed F s = 1 := by
  have hd : deriv (J F) s = 0 := by
    rw [J_deriv h.smooth,flat_deriv (contDiff_pi.mp h.smooth 0)
      (fun t ht => congrFun (h.vanish t ht) 0) (by linarith [hs.2]),
      flat_deriv (contDiff_pi.mp h.smooth 1) (fun t ht => congrFun (h.vanish t ht) 1)
        (by linarith [hs.1]),sub_zero]
  have hw : s ∈ Icc (1/2:ℝ) (3/2) := by
    unfold R at hs
    constructor <;> linarith [hs.1,hs.2]
  rw [speed,reciprocal,window_one hw,hd]
  norm_num

theorem speed_product (F : ℝ → Fin 2 → ℝ) {s : ℝ} (hs : 0 < s) (hw : window s = 0) :
    s ^ 2 * speed F s = s⁻¹ := by
  rw [speed, reciprocal, hw, zero_mul, zero_add, sub_zero, one_mul]
  field_simp

theorem large (F : ℝ → Fin 2 → ℝ) :
    Tendsto (fun s : ℝ => s^2 * speed F s) atTop (𝓝 0) := by
  apply tendsto_inv_atTop_zero.congr'
  filter_upwards [eventually_ge_atTop (2:ℝ)] with s hs
  have hw : window s = 0 := by
    rw [window, Real.smoothTransition.zero_of_nonpos (by linarith : 4-2*s ≤ 0),mul_zero]
  exact (speed_product F (by linarith : 0 < s) hw).symm

theorem small (F : ℝ → Fin 2 → ℝ) :
    Tendsto (fun s : ℝ => s^2 * speed F s) (𝓝[>] 0) atTop := by
  apply tendsto_inv_nhdsGT_zero.congr'
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/4)] with s hs
  have hw : window s = 0 := by
    rw [window, Real.smoothTransition.zero_of_nonpos (by linarith [hs.2] : 4*s-1 ≤ 0),zero_mul]
  exact (speed_product F hs.1 hw).symm

theorem separated (hε : Small ε) (F : ℝ → Fin 2 → ℝ) :
    SeparatedLimits (f ε) (speed F) := by
  have hl : Tendsto (fun s : ℝ => (↑(s^2 * speed F s) : EReal)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,EReal.coe_zero] using!
      (continuous_coe_real_ereal.tendsto 0).comp (large F)
  have hs : Tendsto (fun s : ℝ => (↑(s^2 * speed F s) : EReal)) (𝓝[>] 0) (𝓝 ⊤) :=
    EReal.tendsto_coe_atTop.comp (small F)
  apply SeparatedLimits.of_pointwise (f_pos hε)
  intro u
  rw [hl.limsup_eq,hs.liminf_eq]
  exact ⟨EReal.coe_pos.mpr (one_div_pos.mpr (f_pos hε u)), EReal.coe_lt_top _⟩

theorem stationary (hε : Small ε) (h : Perturbation F) (y : ℝ) :
    ∃ M : Surface 2, M.h = Hp ε 0 y ∧ M.σ = g ε ∧ Stationary (f ε) (speed F) M 1 := by
  obtain ⟨M,he,hg⟩ := surface hε (by norm_num [R] : (0:ℝ) ∈ Icc 0 R) y
  refine ⟨M,he,hg,fun u => ?_⟩
  have hu : Hp ε 0 y u ∈ Icc (1-R) (1+R) := by
    simpa only [add_zero] using Hp_bounds hε (le_refl 0) y u
  rw [he,hg,f_apply hε,speed_one h hu,mul_one,one_div,inv_mul_cancel₀ (g_pos hε u).ne']

theorem speed_exists (hε : Small ε) (h : ContDiff ℝ ∞ F) (hz : ∀ s ≤ 0, F s = 0) :
    ∃ G : ℝ → Fin 2 → ℝ, (∀ᶠ s in 𝓝 0, G s = F s) ∧ Perturbation G ∧
      Speed (speed G) ∧ SeparatedLimits (f ε) (speed G) ∧
      ∀ y, ∃ M : Surface 2, M.h = Hp ε 0 y ∧ M.σ = g ε ∧ Stationary (f ε) (speed G) M 1 := by
  obtain ⟨G,hg,hz,he,hb⟩ := cutoff h hz
  have hp : Perturbation G := ⟨hg,hz,hb⟩
  exact ⟨G,he,hp,speed_smooth hp,separated hε _,stationary hε hp⟩

end Orlicz.Counter
