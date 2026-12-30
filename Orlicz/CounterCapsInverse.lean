import Orlicz.CounterCapsChart

/-! # The inverse of the coordinate map near the equator -/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace Orlicz.Counter

set_option maxHeartbeats 600000
set_option synthInstance.maxSize 1024

theorem extend_germ {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {j : E → V} {x : E} (h : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ j z) :
    ∃ k : E → V, ContDiff ℝ ∞ k ∧ k =ᶠ[𝓝 x] j := by
  obtain ⟨b,hb,_,hc,_,he⟩ := exists_contDiff_tsupport_subset (n := ⊤)
    (show {z | ContDiffAt ℝ ∞ j z} ∈ 𝓝 x from h)
  let a := fun z => Real.smoothTransition (2*b z)
  have ha : ContDiff ℝ ∞ a :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul hc)
  refine ⟨fun z => a z • j z,contDiff_iff_contDiffAt.mpr fun z => ?_,?_⟩
  · by_cases hz : z ∈ tsupport b
    · exact ha.contDiffAt.smul (hb hz)
    · apply (contDiffAt_const (c := (0:V))).congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport b).isOpen_compl.mem_nhds hz] with w hw
      simp [a,image_eq_zero_of_notMem_tsupport (show w ∉ tsupport b from hw)]
  · filter_upwards [(hc.continuous.tendsto x).eventually
      (lt_mem_nhds (show (1:ℝ)/2 < b x by rw [he]; norm_num))] with z hz
    rw [show a z = 1 from Real.smoothTransition.one_of_one_le (by linarith), one_smul]

theorem invertible (ε : ℝ) :
    (fderiv ℝ (equation ε) center ∘L
      ContinuousLinearMap.inr ℝ (Param × Plane) (Ambient 2)).IsInvertible := by
  have hd := ((equation_smooth ε).differentiableAt (by simp)).hasFDerivAt.comp (e 0)
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0 : Param × Plane) (e 0))
  have he : equation ε ∘ Prod.mk (0 : Param × Plane) =
      fun w => w-e 0 := by
    funext w
    simp [equation,back_zero]
  rw [he] at hd
  refine ⟨ContinuousLinearEquiv.refl ℝ _,?_⟩
  exact ((hasFDerivAt_id (𝕜 := ℝ) (e 0)).sub_const (e 0)).unique hd

structure Chart (ε : ℝ) where
  ψ : Param × Plane → Ambient 2
  smooth : ContDiff ℝ ∞ ψ
  fixed : ∀ᶠ q in 𝓝 (0 : Param × Plane), ψ q = back ε q.1 q.2 (ψ q)
  unique : ∀ᶠ q in 𝓝 center, q.2 = back ε q.1.1 q.1.2 q.2 → ψ q.1 = q.2

theorem chart_exists (ε : ℝ) : Nonempty (Chart ε) := by
  have hc := equation_smooth ε
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  have hh := invertible ε
  let k := hc.implicitFunction hn hh
  have hs : ∀ᶠ z in 𝓝 (0 : Param × Plane), ContDiffAt ℝ ∞ k z :=
    ((hc.contDiffAt_implicitFunction hn hh).eventually (by simp)).mono fun _ hz =>
      hz.of_le le_top
  obtain ⟨j,hj,he⟩ := extend_germ hs
  refine ⟨j,hj,?_,?_⟩
  · filter_upwards [he,hc.eventually_apply_implicitFunction hn hh] with q hq h₁
    rw [equation_center] at h₁
    rw [hq]
    exact sub_eq_zero.mp h₁
  · filter_upwards [he.comp_tendsto (continuous_fst.tendsto center),
      hc.eventually_apply_eq_iff_implicitFunction hn hh] with q hq h₁ h₂
    exact hq.trans (h₁.mp ((sub_eq_zero.mpr h₂).trans (equation_center _).symm))

end Orlicz.Counter
