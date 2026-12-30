import Orlicz.CounterTimeMap
import Orlicz.CounterVolReflectionFlow
import Orlicz.Flows

/-! # Comparison of the time map with a smooth solution -/

noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff NNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical ChristoffelMinkowski.Short
open TauCeti TauCeti.ParabolicSpaceTime
open ParabolicCurvature.Analysis


namespace Orlicz.Counter.Time

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 750000

attribute [local instance] derivativesGroup derivativesSpace bilinearGroup bilinearSpace
  dualGroup dualSpace derivativesFinite

open ParabolicCurvature ParabolicCurvature.Evolution



variable {α : ℝ≥0} {T s : ℝ} {X : Path 2} {G : Point 2 → ℝ}
    {f₀ : Profile 2} {ϕ : ℝ → ℝ}

def shiftedSupport (X : Path 2) (s t : ℝ) := (X.M (s+t)).K.innerSupportFun

theorem smooth_slab (hd : X.D = Ici 0) (H : X.SmoothTime) (hs : 0 ≤ s) (hT : 0 < T) :
    Continuous (fun q : Icc (0:ℝ) T × Directions 2 =>
      data (shiftedSupport X s q.1) q.2.val) := by
  obtain ⟨U,hU,_,v,hv,hv'⟩ := H (s+T) (by rw [hd]; exact add_nonneg hs hT.le)
  let c (q : Icc (0:ℝ) T × Directions 2) := (s+q.1.val,q.2.val)
  have hc : Continuous c := (continuous_const.add
    (continuous_subtypeVal.comp continuous_fst)).prodMk (continuous_subtypeVal.comp continuous_snd)
  have hh (t : Icc (0:ℝ) T) : s+t.val ∈ Ico 0 U :=
    ⟨add_nonneg hs t.prop.1,lt_of_le_of_lt (by linarith [t.prop.2]) hU⟩
  have he (t : Icc (0:ℝ) T) : shiftedSupport X s t = v (s+t.val) := by
    rw [hv _ (hh t),Path.h,Path.homogeneous_support]
    rfl
  simp_rw [he]
  change Continuous ((fun p : ℝ × Ambient 2 => data (v p.1) p.2) ∘ c)
  exact continuous_iff_continuousAt.mpr fun q =>
    (Path.data_smooth (hv' _ (hh q.1) q.2)).continuousAt.comp (f:=c) hc.continuousAt

theorem classical (A : Scalar.Operator f₀ ϕ G)
    (hd : X.D = Ici 0) (hn : X.Local) (H : X.SmoothTime)
    (he : ∀ t ∈ X.D, ∀ u, HasDerivWithinAt (fun z => X.h z u) (X.v f₀ ϕ t u) X.D t)
    (hs : 0 ≤ s) (hT : 0 < T) : ClassicalSolution T G (shiftedSupport X s) := by
  refine ⟨fun t x => (Scalar.support_smooth (X.M (s+t.val)) x).of_le (by simp),
    smooth_slab hd H hs hT,fun t x => (Scalar.initial (X.M (s+t.val))).2 x,?_⟩
  intro t x
  have hm : MapsTo (fun z => s+z) (Icc 0 T) X.D :=
    fun z hz => hd.symm ▸ (mem_Ici.mpr (add_nonneg hs hz.1))
  let M := X.M (s+t.val)
  have hv : X.v f₀ ϕ (s+t.val) x = G (data M.K.innerSupportFun x.val) := by
    rw [A.value _ ((Scalar.initial M).2 x) _ (Scalar.initial_radii M x) (unit_norm x),
      Path.v,hn _ (hm t.prop),velocity,one_mul,M.density x]
    change _ = Paper.radial f₀ x.val * M.h x * ϕ (M.h x) * M.σ x - M.h x
    rw [Paper.radial_val]
  have ht := (he _ (hm t.prop) x).comp (t:ℝ)
    (((hasDerivAt_id' (t:ℝ)).const_add s).hasDerivWithinAt) hm
  rw [mul_one,hv] at ht
  exact ht

theorem compare (A : Scalar.Operator f₀ ϕ G)
    (hd : X.D = Ici 0) (hn : X.Local) (H : X.SmoothTime)
    (he : ∀ t ∈ X.D, ∀ u, HasDerivWithinAt (fun z => X.h z u) (X.v f₀ ϕ t u) X.D t)
    (hs : 0 ≤ s) (hT : 0 < T) {b c : Profile 2} {ε M : ℝ} {p : ℝ × ℝ}
    (h : Segment α G T b c ε p M) (hi : X.h s = b) :
    X.h (s+T) = c ∧ ∀ t ∈ Icc 0 T, ∀ x, |X.h (s+t) x - Hp ε p.1 p.2 x| ≤ M := by
  obtain ⟨Y,u,hu,hv,hb,hy,hw,hg⟩ := h
  have hc : ClassicalSolution T G u := by
    refine ⟨hw,?_,fun t x => (hg x t).1 ▸ hy _,fun t x => (hg x t).2⟩
    exact (Y.continuous.comp (continuous_slabMk.comp
      (continuous_snd.prodMk continuous_fst))).congr fun q => (hg q.2 q.1).1
  have hh (t : Icc (0:ℝ) T) (x : Directions 2) : X.h (s+t.val) x = u t x.val := by
    apply (classical A hd hn H he hs hT).unique hc A _ t x
    intro z
    change X.h (s+0) z = _
    rw [add_zero,hi,hu]
  exact ⟨ContinuousMap.ext fun x => (hh ⟨T,hT.le,le_rfl⟩ x).trans (hv x),
    fun t ht x => by rw [hh ⟨t,ht⟩ x]; exact hb _ _⟩

end Orlicz.Counter.Time
