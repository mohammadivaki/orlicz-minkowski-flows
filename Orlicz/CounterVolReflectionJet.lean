import Orlicz.CounterVolReflectionBase
import Orlicz.CounterTimeApprox
import ParabolicCurvature.Analysis.Bridge

/-! # The scalar operator under reflection for twice differentiable support functions -/

noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff NNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical ChristoffelMinkowski.Short
open TauCeti TauCeti.ParabolicSpaceTime
open ParabolicCurvature ParabolicCurvature.Analysis ParabolicCurvature.Evolution

namespace Orlicz.Counter

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000

attribute [local instance] derivativesGroup derivativesSpace bilinearGroup bilinearSpace
  dualGroup dualSpace derivativesFinite

namespace Time

variable {α : ℝ≥0} {T ε : ℝ} {p : ℝ × ℝ} {b : Space 2 α} {w : Ambient 2 → ℝ}


variable {G : Point 2 → ℝ} {ϕ : ℝ → ℝ} {x : Directions 2}

theorem flip_inside (hw : data w (flip x).val ∈ rootDomain 2) :
    data (w ∘ flipLinear) x.val ∈ rootDomain 2 := by
  refine ⟨norm_ne_zero_iff.mp ((norm_dir x).trans_ne one_ne_zero),hw.2.1,fun v hv => ?_⟩
  have he : ⟪(flip x).val,(flip v).val⟫ = 0 := (flipLinear.inner_map_map _ _).trans hv
  change 0 < ⟪v.val,(state (w ∘ flipLinear) x.val).2.2 v.val⟫
  rw [LabelFlow.state_rotate]
  change 0 < ⟪v.val,flipLinear.symm ((state w (flip x).val).2.2 (flip v).val)⟫
  rw [← flipLinear.inner_map_map v.val (flipLinear.symm _),flipLinear.apply_symm_apply]
  exact hw.2.2 _ he

theorem flip_smooth (hε : Small ε) (A : Scalar.Operator (f ε) ϕ G)
    (hw : Newton.Smooth w) (hi : data w (flip x).val ∈ rootDomain 2) :
    G (data (w ∘ flipLinear) x.val) = G (data w (flip x).val) := by
  have hs : Newton.Smooth (w ∘ flipLinear) :=
    fun z => (hw (flip z)).comp z.val (matrixOf flipLinear).contDiff.contDiffAt
  rw [operator_value A hs _ (flip_inside hi),operator_value A hw _ hi,
    LabelFlow.density_rotate,f_symmetric hε x]
  rfl

theorem at_fixed {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y}
    {f : ℕ → X → Y} (h : Tendsto (fun z : ℕ × X => f z.1 z.2)
      (atTop ×ˢ 𝓝 x) (𝓝 y)) : Tendsto (fun i => f i x) atTop (𝓝 y) := by
  have hp : Tendsto (fun i : ℕ => (i,x)) atTop (atTop ×ˢ 𝓝 x) :=
    tendsto_id.prodMk tendsto_const_nhds
  exact h.comp hp

theorem flip_approx {y : Directions 2}
    (hw : ∀ q : Directions 2, ContDiffAt ℝ 2 w q.val) :
    ∃ v : ℕ → Ambient 2 → ℝ, (∀ i, Newton.Smooth (v i)) ∧
      Tendsto (fun i => delta (v i) y.val) atTop (𝓝 (delta w y.val)) := by
  obtain ⟨v,hv,ht⟩ := smooth_approx hw
  refine ⟨v,hv,?_⟩
  exact @at_fixed (Directions 2) (Point 2) _ _ y (delta w y.val)
    (fun i u => delta (v i) u.val) (ht y)

theorem flip_limits {v : ℕ → Ambient 2 → ℝ}
    (hd : Tendsto (fun i => delta (v i) (flip x).val) atTop (𝓝 (delta w (flip x).val))) :
    Tendsto (fun i => data (v i ∘ flipLinear) x.val) atTop
      (𝓝 (data (w ∘ flipLinear) x.val)) := by
  have hh : Tendsto (fun i => action flipLinear (delta (v i) (flip x).val)) atTop
      (𝓝 (action flipLinear (delta w (flip x).val))) :=
    ((action flipLinear).continuous.tendsto _).comp hd
  simp_rw [data_eq,← action_delta]
  exact tendsto_const_nhds.add hh

theorem flip_twice (hε : Small ε) (A : Scalar.Operator (f ε) ϕ G)
    (hw : ∀ q : Directions 2, ContDiffAt ℝ 2 w q.val)
    (hi : data w (flip x).val ∈ rootDomain 2) :
    G (data (w ∘ flipLinear) x.val) = G (data w (flip x).val) := by
  obtain ⟨v,hv,hd⟩ := flip_approx (y:=flip x) hw
  have he : Tendsto (fun i => data (v i) (flip x).val) atTop (𝓝 (data w (flip x).val)) := by
    simp_rw [data_eq]
    exact tendsto_const_nhds.add hd
  have he' : Tendsto (fun i => data (v i ∘ flipLinear) x.val) atTop
      (𝓝 (data (w ∘ flipLinear) x.val)) := flip_limits hd
  have h (z) (hz : z ∈ rootDomain 2) : ContinuousAt G z :=
    A.smooth.continuousOn.continuousAt ((rootDomain_open 2).mem_nhds hz)
  refine tendsto_nhds_unique ((h _ (flip_inside hi)).tendsto.comp he')
    (((h _ hi).tendsto.comp he).congr' ?_)
  filter_upwards [he.eventually ((rootDomain_open 2).mem_nhds hi)] with i hi'
  exact (flip_smooth hε A (hv i) (x:=x) hi').symm

theorem linked {s : Ambient 2 → ℝ}
    (hw : ∀ x : Directions 2, data w x.val ∈ rootDomain 2)
    (hs : ∀ x : Directions 2, data s x.val ∈ rootDomain 2) :
    Linked (rootDomain 2) w s := by
  intro r hr x
  have hh {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < r * (a-b) + b := by
    rcases le_total a b with h|h
    · nlinarith [hr.2]
    · nlinarith [hr.1]
  refine ⟨by rw [between_base]; exact (hw x).1,hh (hw x).2.1 (hs x).2.1,?_⟩
  intro v hv
  rw [between_base] at hv
  change 0 < ⟪v.val,(r • ((data w x.val).1.2.2 v.val -
    (data s x.val).1.2.2 v.val) + (data s x.val).1.2.2 v.val)⟫
  rw [inner_add_right,real_inner_smul_right,inner_sub_right]
  exact hh ((hw x).2.2 v hv) ((hs x).2.2 v hv)

end Time

end Orlicz.Counter
