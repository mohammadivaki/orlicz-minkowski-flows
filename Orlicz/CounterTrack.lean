import Orlicz.CounterCapsSpeed
import Orlicz.CounterOrbit
import Orlicz.Flows

/-! # The entire arc of smooth subsequential limits -/

noncomputable section
open Set Filter Topology MeasureTheory ConvexBody
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace Orlicz.Counter
set_option maxHeartbeats 600000
variable {ε a T D : ℝ} {F : ℝ → Pair} {X : Path 2} {m : ℕ} {x y : ℕ → ℝ}

structure Tracks (X : Path 2) (ε a T : ℝ) (x y : ℕ → ℝ) : Prop where
  radial : RadialSteps T x
  angle : ∀ i, |y i - gamma a (x i)| ≤ ell (x i)
  close : ∃ e₀ : ℕ → ℝ, Tendsto e₀ atTop (𝓝 0) ∧
    ∀ i : ℕ, ∀ s ∈ Icc 0 T, ∀ u, |X.h (i*T+s) u - Hp ε (x i) (y i) u| ≤ e₀ i

theorem smooth_value {ι : Type} {l : Filter ι} {Y : ι → Surface 2} {L : Surface 2}
    (h : SmoothLimit l Y L) (u : Directions 2) :
    Tendsto (fun i => (Y i).h u) l (𝓝 (L.h u)) := by
  let ev (B : (Ambient 2) [×0]→L[ℝ] ℝ) := B 0
  have hc : Continuous ev := by unfold ev; fun_prop
  have hh := hc.continuousAt.tendsto.comp ((h 0).tendsto_at u.prop)
  simpa only [ev, Function.comp_def,iteratedFDeriv_zero_apply] using! hh

theorem equal_density {L M : Surface 2} (he : L.h = M.h) : L.σ = M.σ := by
  have hk : L.K = M.K := eq_iff_forall_innerSupportFun_sphere_eq.mpr
    (fun u => DFunLike.congr_fun he u)
  have hh : SmoothLimit atTop (fun _ : ℕ => L) M := by
    intro k
    simp only [hk]
    rw [Metric.tendstoUniformlyOn_iff]
    exact fun r hr => Eventually.of_forall fun _ _ _ => by rwa [dist_self]
  exact tendsto_nhds_unique tendsto_const_nhds (Scalar.density_limit hh)

theorem eq_stationary (hε : Small ε) (hF : Perturbation F) {L : Surface 2} {θ : ℝ}
    (he : L.h = Hp ε 0 θ) : Stationary (f ε) (speed F) L 1 := by
  obtain ⟨M,hM,_,hs⟩ := stationary hε hF θ
  have hh := he.trans hM.symm
  intro u
  rw [equal_density hh,hh]
  exact hs u

theorem Hp_cont (ε : ℝ) (u : Directions 2) :
    Continuous (fun p : ℝ × ℝ => Hp ε p.1 p.2 u) := by
  simp only [Hp,ContinuousMap.coe_mk,real_inner_smul_left,e_inner]
  fun_prop

namespace Tracks

variable (A : Tracks X ε a T x y)
include A

theorem limit {k : ℕ → ℕ} {θ : ℝ} (hk : Tendsto k atTop atTop)
    (hy : Tendsto (y ∘ k) atTop (𝓝 θ)) {s : ℕ → ℝ} (hs : ∀ i, s i ∈ Icc 0 T)
    (u : Directions 2) :
    Tendsto (fun i => X.h ((k i)*T+s i) u) atTop (𝓝 (Hp ε 0 θ u)) := by
  obtain ⟨e₀,he,h⟩ := A.close
  have hx : Tendsto x atTop (𝓝 0) := A.radial.limit.mono_right nhdsWithin_le_nhds
  have hh := ((Hp_cont ε u).tendsto (0,θ)).comp ((hx.comp hk).prodMk_nhds hy)
  simp only [Function.comp_def] at hh
  have hc : Tendsto (fun i => X.h ((k i)*T+s i) u - Hp ε (x (k i)) (y (k i)) u)
      atTop (𝓝 0) := squeeze_zero_norm (fun i => by rw [Real.norm_eq_abs]; exact h (k i) _ (hs i) u) (he.comp hk)
  have hr := hc.add hh
  rw [zero_add] at hr
  exact hr.congr fun i => sub_add_cancel _ _

theorem visit (ha : 0 < a) {θ : ℝ} (hθ : θ ∈ Icc (-a) a) :
    ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧ (∀ i, 0 ≤ t i) ∧
      ∀ u, Tendsto (fun i => X.h (t i) u) atTop (𝓝 (Hp ε 0 θ u)) := by
  obtain ⟨k,hk,hy⟩ := A.radial.angles ha A.angle hθ
  refine ⟨fun i => k i*T, (tendsto_natCast_atTop_atTop.comp hk).atTop_mul_const A.radial.time,
    fun i => mul_nonneg (by positivity) A.radial.time.le,fun u => ?_⟩
  simpa using A.limit hk hy (s:=fun _ => 0) (fun _ => ⟨le_rfl,A.radial.time.le⟩) u

theorem reaches (ha : 0 < a) (hε : Small ε) (hF : Perturbation F) (hn : X.Local)
    (hd : X.D = Ici 0) (hc : X.Precompact) {θ : ℝ} (hθ : θ ∈ Icc (-a) a) :
    ∃ L, L.h = Hp ε 0 θ ∧ X.Cluster (f ε) (speed F) L 1 := by
  obtain ⟨t,ht,ht₀,hu⟩ := A.visit ha hθ
  obtain ⟨L,j,hj,h⟩ := hc t ht
  have he : L.h = Hp ε 0 θ := ContinuousMap.ext fun u =>
    tendsto_nhds_unique (smooth_value h.1 u) ((hu u).comp hj.tendsto_atTop)
  have hs (i) : (t ∘ j) i ∈ X.D := hd.symm ▸ (mem_Ici.mpr (ht₀ (j i)))
  exact ⟨L,he,one_pos,eq_stationary hε hF he,t ∘ j,ht.comp hj.tendsto_atTop,hs,h,
    tendsto_const_nhds.congr (fun i => (hn _ (hs i)).symm)⟩

theorem only (ha : 0 < a) {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (ht₀ : ∀ i, 0 ≤ t i) {b : Directions 2 → ℝ}
    (h : ∀ u, Tendsto (fun i => X.h (t i) u) atTop (𝓝 (b u))) :
    ∃ θ ∈ Icc (-a) a, ∀ u, b u = Hp ε 0 θ u := by
  have hT := A.radial.time
  let k (i : ℕ) := ⌊t i / T⌋₊
  let s (i : ℕ) := t i - k i*T
  have hk : Tendsto k atTop atTop := tendsto_nat_floor_atTop.comp (ht.atTop_div_const hT)
  have hs (i) : s i ∈ Icc 0 T := by
    have hl := (le_div_iff₀ hT).mp (Nat.floor_le (div_nonneg (ht₀ i) hT.le))
    have hu := (div_lt_iff₀ hT).mp (Nat.lt_floor_add_one (t i/T))
    unfold s k
    constructor <;> linarith
  let w (i) := gamma a (x (k i))
  have hw (i) : w i ∈ Icc (-a) a := by
    apply abs_le.mp
    unfold w gamma
    rw [abs_mul,abs_of_pos ha]
    exact mul_le_of_le_one_right ha.le (Real.abs_sin_le_one _)
  obtain ⟨θ,hθ,j,hj,hθ'⟩ := isCompact_Icc.tendsto_subseq hw
  refine ⟨θ,hθ,fun u => ?_⟩
  have he : Tendsto (fun i => y i - gamma a (x i)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun i => by rw [Real.norm_eq_abs]; exact A.angle i)
      (ell_tendsto.comp A.radial.limit)
  have hk' := hk.comp hj.tendsto_atTop
  have hy : Tendsto (y ∘ k ∘ j) atTop (𝓝 θ) := by
    have hh := (he.comp hk').add hθ'
    rw [zero_add] at hh
    exact hh.congr fun i => sub_add_cancel _ _
  have hu := A.limit hk' hy (s:=s ∘ j) (fun i => hs _) u
  simp only [Function.comp_apply,s,add_sub_cancel] at hu
  exact tendsto_nhds_unique ((h u).comp hj.tendsto_atTop) hu

end Tracks
end Orlicz.Counter
