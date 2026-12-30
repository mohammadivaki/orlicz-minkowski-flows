import ChristoffelMinkowski.SupportData
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp

/-! # Scalar calculus in a principal frame

At each spacetime point the curves γ are spatial geodesics in principal
directions. The curve τ varies the time at fixed normal. We only need
that the spatial curves stay in the same compact slab and that τ stays
there for sufficiently small negative increments away from time zero.
The sign of the time derivative at an extremum is one-sided.
-/

noncomputable section
namespace Orlicz.Regularity
open Set Filter Topology
open scoped ContDiff

variable {X : Type} {n : ℕ}

structure Frame (n : ℕ) (X : Type) where
  top : TopologicalSpace X
  init : Set X
  slab : X → Set X
  start : @IsCompact X top init
  compact_slab : ∀ y, @IsCompact X top (slab y)
  mem : ∀ y, y ∈ slab y
  γ : X → Fin n → ℝ → X
  τ : X → ℝ → X
  γ₀ : ∀ x i, γ x i 0 = x
  τ₀ : ∀ x, τ x 0 = x
  spatial_mem : ∀ y x, x ∈ slab y → ∀ i t, γ x i t ∈ slab y
  past : ∀ y x, x ∈ slab y → x ∉ init → ∀ᶠ t in 𝓝[<] (0:ℝ), τ x t ∈ slab y

namespace Frame

variable (D : Frame n X) {u v : X → ℝ}

open Classical in
def side (x : X) := if x ∈ D.init then Ici (0:ℝ) else Iic 0

def smooth (u : X → ℝ) :=
  @Continuous X ℝ D.top _ u ∧
  (∀ x, DifferentiableWithinAt ℝ (fun t => u (D.τ x t)) (D.side x) 0) ∧
  ∀ x i, ContDiff ℝ 2 (fun t => u (D.γ x i t))

def dt (u : X → ℝ) (x : X) := derivWithin (fun t => u (D.τ x t)) (D.side x) 0
def G (u : X → ℝ) (x : X) (i : Fin n) := deriv (fun t => u (D.γ x i t)) 0
def H (u : X → ℝ) (x : X) (i : Fin n) := deriv (deriv (fun t => u (D.γ x i t))) 0

private theorem unique (x : X) : UniqueDiffWithinAt ℝ (D.side x) 0 := by
  unfold side
  split
  · exact uniqueDiffWithinAt_Ici _
  · exact uniqueDiffWithinAt_Iic _

private theorem first {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (t : ℝ) :
    HasDerivAt g (deriv g t) t := (hg.differentiable (by simp) t).hasDerivAt

private theorem second {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) :
    HasDerivAt (deriv g) (deriv (deriv g) 0) 0 := by
  have hd : ContDiff ℝ 1 (deriv g) := ContDiff.deriv' hg
  exact (hd.differentiable (by simp) 0).hasDerivAt

theorem const (a : ℝ) : D.smooth (fun _ => a) := by
  let _ := D.top
  exact ⟨continuous_const,fun _ => differentiableWithinAt_const _,fun _ _ => contDiff_const⟩

theorem sub (hu : D.smooth u) (hv : D.smooth v) : D.smooth (fun x => u x - v x) := by
  let _ := D.top
  exact ⟨hu.1.sub hv.1,fun x => (hu.2.1 x).sub (hv.2.1 x),
    fun x i => (hu.2.2 x i).sub (hv.2.2 x i)⟩

theorem mul (hu : D.smooth u) (hv : D.smooth v) : D.smooth (fun x => u x * v x) := by
  let _ := D.top
  exact ⟨hu.1.mul hv.1,fun x => (hu.2.1 x).mul (hv.2.1 x),
    fun x i => (hu.2.2 x i).mul (hv.2.2 x i)⟩

theorem div (hu : D.smooth u) (hv : D.smooth v) (hp : ∀ x, 0 < v x) :
    D.smooth (fun x => u x / v x) := by
  let _ := D.top
  exact ⟨hu.1.div hv.1 (fun _ => (hp _).ne'),fun x => (hu.2.1 x).div (hv.2.1 x) (hp _).ne',
    fun x i => (hu.2.2 x i).div (hv.2.2 x i) (fun _ => (hp _).ne')⟩

theorem constD (a : ℝ) (x : X) (i : Fin n) :
    D.dt (fun _ => a) x = 0 ∧ D.G (fun _ => a) x i = 0 ∧ D.H (fun _ => a) x i = 0 := by
  refine ⟨((hasDerivAt_const (0:ℝ) a).hasDerivWithinAt).derivWithin (D.unique x),
    deriv_const _ _,?_⟩
  simp [H,deriv_const']

private theorem sub_second {g f : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (hf : ContDiff ℝ 2 f) :
    deriv (deriv (fun t => g t - f t)) 0 = deriv (deriv g) 0 - deriv (deriv f) 0 := by
  have he : deriv (fun t => g t - f t) = fun t => deriv g t - deriv f t :=
    funext fun t => ((first hg t).sub (first hf t)).deriv
  rw [he]
  exact ((second hg).sub (second hf)).deriv

theorem subD (hu : D.smooth u) (hv : D.smooth v) (x : X) (i : Fin n) :
    D.dt (fun z => u z - v z) x = D.dt u x - D.dt v x ∧
    D.G (fun z => u z - v z) x i = D.G u x i - D.G v x i ∧
    D.H (fun z => u z - v z) x i = D.H u x i - D.H v x i :=
  ⟨((hu.2.1 x).hasDerivWithinAt.sub (hv.2.1 x).hasDerivWithinAt).derivWithin (D.unique x),
    ((first (hu.2.2 x i) 0).sub (first (hv.2.2 x i) 0)).deriv,
    sub_second (hu.2.2 x i) (hv.2.2 x i)⟩

private theorem mul_second {g f : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (hf : ContDiff ℝ 2 f) :
    deriv (deriv (fun t => g t * f t)) 0 =
      deriv (deriv g) 0 * f 0 + 2 * deriv g 0 * deriv f 0 + g 0 * deriv (deriv f) 0 := by
  have he : deriv (fun t => g t * f t) = fun t => deriv g t * f t + g t * deriv f t :=
    funext fun t => ((first hg t).mul (first hf t)).deriv
  rw [he]
  exact (((second hg).mul (first hf 0)).add ((first hg 0).mul (second hf))).deriv.trans
    (by ring)

theorem mulD (hu : D.smooth u) (hv : D.smooth v) (x : X) (i : Fin n) :
    D.dt (fun z => u z * v z) x = D.dt u x * v x + u x * D.dt v x ∧
    D.G (fun z => u z * v z) x i = D.G u x i * v x + u x * D.G v x i ∧
    D.H (fun z => u z * v z) x i =
      D.H u x i * v x + 2 * D.G u x i * D.G v x i + u x * D.H v x i := by
  refine ⟨?_,?_,?_⟩
  · simpa only [D.τ₀,Pi.mul_def,dt] using
      ((hu.2.1 x).hasDerivWithinAt.mul (hv.2.1 x).hasDerivWithinAt).derivWithin (D.unique x)
  · simpa only [D.γ₀,Pi.mul_def,G] using
      ((first (hu.2.2 x i) 0).mul (first (hv.2.2 x i) 0)).deriv
  · simpa only [D.γ₀,G,H] using mul_second (hu.2.2 x i) (hv.2.2 x i)


private theorem dψ {ψ : ℝ → ℝ} (hψ : ContDiffOn ℝ ∞ ψ (Ioi 0)) {t : ℝ} (ht : 0 < t) :
    HasDerivAt ψ (deriv ψ t) t :=
  ((hψ.differentiableOn (by simp)).differentiableAt (Ioi_mem_nhds ht)).hasDerivAt

private theorem chain_second {g ψ : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (hp : ∀ t, 0 < g t) (hψ : ContDiffOn ℝ ∞ ψ (Ioi 0)) :
    deriv (deriv (fun t => ψ (g t))) 0 =
      deriv ψ (g 0) * deriv (deriv g) 0 + deriv (deriv ψ) (g 0) * (deriv g 0)^2 := by
  have he : deriv (fun t => ψ (g t)) = fun t => deriv ψ (g t) * deriv g t :=
    funext fun t => ((dψ hψ (hp t)).comp t (first hg t)).deriv
  rw [he]
  have hψ' : ContDiffOn ℝ ∞ (deriv ψ) (Ioi 0) := hψ.deriv_of_isOpen isOpen_Ioi (by simp)
  have hh := (dψ hψ' (hp 0)).comp 0 (first hg 0)
  exact (hh.mul (second hg)).deriv.trans (by simp only [Function.comp_apply]; ring)

theorem chain {ψ : ℝ → ℝ} (hu : D.smooth u) (hp : ∀ x, 0 < u x)
    (hψ : ContDiffOn ℝ ∞ ψ (Ioi 0)) :
    D.smooth (fun x => ψ (u x)) ∧ ∀ x i,
    D.dt (fun z => ψ (u z)) x = deriv ψ (u x) * D.dt u x ∧
    D.G (fun z => ψ (u z)) x i = deriv ψ (u x) * D.G u x i ∧
    D.H (fun z => ψ (u z)) x i =
      deriv ψ (u x) * D.H u x i + deriv (deriv ψ) (u x) * (D.G u x i)^2 := by
  let _ := D.top
  refine ⟨⟨hψ.continuousOn.comp_continuous hu.1 hp,?_,?_⟩,fun x i => ⟨?_,?_,?_⟩⟩
  · intro x
    exact ((dψ hψ (hp (D.τ x 0))).comp_hasDerivWithinAt 0
      (hu.2.1 x).hasDerivWithinAt).differentiableWithinAt
  · intro x i
    exact (hψ.of_le (by simp)).comp_contDiff (hu.2.2 x i) (fun _ => hp _)
  · simpa only [D.τ₀,Function.comp_def,dt] using
      ((dψ hψ (hp (D.τ x 0))).comp_hasDerivWithinAt 0
        (hu.2.1 x).hasDerivWithinAt).derivWithin (D.unique x)
  · simpa only [D.γ₀,Function.comp_def,G] using
      ((dψ hψ (hp (D.γ x i 0))).comp 0 (first (hu.2.2 x i) 0)).deriv
  · simpa only [D.γ₀,G,H] using chain_second (hu.2.2 x i) (fun _ => hp _) hψ

private theorem log_smooth : ContDiffOn ℝ ∞ Real.log (Ioi 0) :=
  Real.contDiffOn_log.mono (fun _ h => (show (0:ℝ) < _ from h).ne')

theorem log (hu : D.smooth u) (hp : ∀ x, 0 < u x) : D.smooth (fun x => Real.log (u x)) :=
  (D.chain hu hp log_smooth).1

theorem logD (hu : D.smooth u) (hp : ∀ x, 0 < u x) (x : X) (i : Fin n) :
    D.dt (fun z => Real.log (u z)) x = D.dt u x / u x ∧
    D.H (fun z => Real.log (u z)) x i = D.H u x i / u x - (D.G u x i / u x)^2 := by
  have he := (D.chain hu hp log_smooth).2 x i
  rw [he.1,he.2.2,Real.deriv_log',show Inv.inv (u x) = (u x)⁻¹ from rfl,
    show deriv Inv.inv (u x) = -((u x)^2)⁻¹ from deriv_inv]
  constructor <;> simp only [div_eq_mul_inv] <;> ring


theorem initial (hu : D.smooth u) : ∃ A B, ∀ x ∈ D.init, u x ∈ Icc A B := by
  let _ := D.top
  obtain ⟨A,hA⟩ := D.start.bddBelow_image hu.1.continuousOn
  obtain ⟨B,hB⟩ := D.start.bddAbove_image hu.1.continuousOn
  exact ⟨A,B,fun x hx => ⟨hA ⟨x,hx,rfl⟩,hB ⟨x,hx,rfl⟩⟩⟩

private theorem past_slope (hu : D.smooth u) {x : X} (hx : x ∉ D.init) :
    Tendsto (slope (fun t => u (D.τ x t)) 0) (𝓝[<] 0) (𝓝 (D.dt u x)) := by
  apply (hasDerivWithinAt_iff_tendsto_slope' (show (0:ℝ) ∉ Iio 0 by simp)).mp
  exact (hu.2.1 x).hasDerivWithinAt.mono (by rw [side,ite_eq_right hx]; exact Iio_subset_Iic_self)

/-- The time derivative at a maximum is nonnegative, including at the
last time of the slab. The Hessian inequalities hold along all γᵢ. -/
theorem maximum (hu : D.smooth u) (y : X) :
    ∃ x, u y ≤ u x ∧
      (x ∈ D.init ∨ (0 ≤ D.dt u x ∧ ∀ i, D.G u x i = 0 ∧ D.H u x i ≤ 0)) := by
  let _ := D.top
  obtain ⟨x,hx,hm⟩ := (D.compact_slab y).exists_isMaxOn ⟨y,D.mem y⟩ hu.1.continuousOn
  refine ⟨x,hm (D.mem y),or_iff_not_imp_left.mpr fun h => ⟨?_,fun i => ?_⟩⟩
  · apply ge_of_tendsto (D.past_slope hu h)
    filter_upwards [self_mem_nhdsWithin,D.past y x hx h] with t ht ht'
    rw [slope_def_field,D.τ₀,sub_zero]
    exact div_nonneg_of_nonpos (sub_nonpos.mpr (hm ht')) (le_of_lt ht)
  let g (t) := u (D.γ x i t)
  have he (t) : g t ≤ g 0 := by
    unfold g
    rw [D.γ₀]
    exact hm (D.spatial_mem y x hx i t)
  have hm' : IsLocalMax g 0 := Eventually.of_forall he
  have hg := hu.2.2 x i
  exact ⟨hm'.hasDerivAt_eq_zero (first hg 0),neg_nonneg.mp
    (ChristoffelMinkowski.WeakLimit.second_nonneg (f := -g)
      (fun t => neg_le_neg (he t)) (Eventually.of_forall fun t => (first hg t).neg)
      (second hg).neg)⟩

theorem minimum (hu : D.smooth u) (y : X) :
    ∃ x, u x ≤ u y ∧
      (x ∈ D.init ∨ (D.dt u x ≤ 0 ∧ ∀ i, 0 ≤ D.H u x i)) := by
  let _ := D.top
  obtain ⟨x,hx,hm⟩ := (D.compact_slab y).exists_isMinOn ⟨y,D.mem y⟩ hu.1.continuousOn
  refine ⟨x,hm (D.mem y),or_iff_not_imp_left.mpr fun h => ⟨?_,fun i => ?_⟩⟩
  · apply le_of_tendsto (D.past_slope hu h)
    filter_upwards [self_mem_nhdsWithin,D.past y x hx h] with t ht ht'
    rw [slope_def_field,D.τ₀,sub_zero]
    exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hm ht')) (le_of_lt ht)
  have hg := hu.2.2 x i
  apply ChristoffelMinkowski.WeakLimit.second_nonneg _
    (Eventually.of_forall (first hg)) (second hg)
  intro t
  rw [D.γ₀]
  exact hm (D.spatial_mem y x hx i t)

end Frame
end Orlicz.Regularity
