import Orlicz.NormalizedShortRatio
import Orlicz.Compactness

/-! # Control of the multiplier by the ratios of the supports

The numerator is a multiple of the volume. An upper bound for a
support ratio yields an inclusion after dilation and an upper
bound for the corresponding volume ratio. For the denominator it
suffices to estimate the first derivative of s/ϕ(s) on a compact
subinterval of the positive half-line.
-/

noncomputable section

open Set Filter Topology MeasureTheory ConvexBody
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace Orlicz.Nonlocal

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000

variable {n : ℕ} {a b t T U : ℝ} {μ : Measure (Directions n)} {f : Profile n}
    {ϕ : ℝ → ℝ} {Y Z : ℝ → Surface n} {u : Directions n} {M N : Surface n}
    {η ξ : C(Icc (0:ℝ) T,ℝ)}

open scoped Pointwise

private theorem dilate_volume {δ : ℝ} (hd : 0 ≤ δ)
    (h : ∀ x, M.h x ≤ (1+δ) * N.h x) :
    vol M.K ≤ (1+δ)^(n+1) * vol N.K := by
  have hp : 0 ≤ 1 + δ := by positivity
  have hi : M.K ≤ (1+δ) • N.K := by
    apply le_iff_forall_innerSupportFun_sphere_le.mpr
    intro x
    rw [innerSupportFun_smul hp]
    exact h x
  have hv : vol M.K ≤ vol ((1 + δ) • N.K) := measureReal_mono (show (M.K : Set (Ambient n)) ⊆
      ((1+δ) • N.K : Body n) from hi) ((1+δ) • N.K).isCompact.measure_ne_top
  change vol M.K ≤ volume.real ((1+δ) • (N.K : Set (Ambient n))) at hv
  rw [show volume.real ((1+δ) • (N.K : Set (Ambient n))) =
      (volume ((1+δ) • (N.K : Set (Ambient n)))).toReal from rfl,Measure.addHaar_smul_of_nonneg volume hp,
    finrank_euclideanSpace_fin,ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg hp _)] at hv
  exact hv

variable [IsFiniteMeasure μ]

private theorem uniform_moment (d : Datum f μ) (P : Speed ϕ)
    (ha : 0 < a) (hab : a ≤ b) :
    ∃ m : ℝ, 0 < m ∧ ∀ M : Surface n, (∀ x, M.h x ∈ Icc a b) → m ≤ moment μ ϕ M := by
  obtain ⟨l,_,hl,_,h⟩ := bounds_of_compact ha hab (g:=fun s => s / ϕ s)
    (continuousOn_id.div P.smooth.continuousOn (fun s hs => (P.pos _ hs).ne'))
    (fun s hs => div_pos hs (P.pos _ hs))
  let _ := d.openPos
  obtain ⟨u⟩ := directions_nonempty n
  have hμ : 0 < μ.real univ :=
    ENNReal.toReal_pos (isOpen_univ.measure_pos μ ⟨u,mem_univ _⟩).ne' (measure_ne_top μ _)
  refine ⟨μ.real univ * l,mul_pos hμ hl,fun M hM => ?_⟩
  have hi : Integrable (fun x => M.h x / ϕ (M.h x)) μ :=
    cint (M.h.continuous.div (P.comp M) (fun x => (P.pos _ (M.pos x)).ne'))
  simpa only [moment,integral_const,smul_eq_mul] using
    integral_mono (integrable_const l) hi (fun x => (h _ (hM x)).1)

private theorem moment_change (μ : Measure (Directions n)) [IsFiniteMeasure μ]
    (P : Speed ϕ) (ha : 0 < a) (hab : a ≤ b) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {M N : Surface n},
      (∀ x, M.h x ∈ Icc a b) → (∀ x, N.h x ∈ Icc a b) →
      ∀ δ : ℝ, 0 ≤ δ → (∀ x, M.h x ≤ (1+δ) * N.h x) →
      (∀ x, N.h x ≤ (1+δ) * M.h x) → moment μ ϕ N - moment μ ϕ M ≤ D * δ := by
  obtain ⟨L,hL,h⟩ := lipschitz_on_segment (b:=b) ha
    (g:=fun s => s / ϕ s) (contDiffOn_id.div P.smooth (fun s hs => (P.pos _ hs).ne'))
  have hb := ha.trans_le hab
  refine ⟨μ.real univ * (L*b),by positivity,?_⟩
  intro M N hM hN δ hd h₁ h₂
  have hi (K : Surface n) : Integrable (fun x => K.h x / ϕ (K.h x)) μ :=
    cint (K.h.continuous.div (P.comp K) (fun x => (P.pos _ (K.pos x)).ne'))
  have hs (x) : |N.h x - M.h x| ≤ b*δ := by
    rw [abs_le]
    constructor
    · linarith only [h₁ x,mul_le_mul_of_nonneg_right (hN x).2 hd]
    linarith only [h₂ x,mul_le_mul_of_nonneg_right (hM x).2 hd]
  rw [moment,moment,← integral_sub (hi N) (hi M),mul_assoc,mul_assoc]
  have hh := integral_mono ((hi N).sub (hi M)) (integrable_const (L*(b*δ)))
    (fun x => (le_abs_self _).trans ((h _ (hN x) _ (hM x)).trans
      (mul_le_mul_of_nonneg_left (hs x) hL)))
  simpa only [integral_const,smul_eq_mul,Pi.sub_apply] using hh

theorem multiplier_bounds (d : Datum f μ) (P : Speed ϕ) (ha : 0 < a) (hab : a ≤ b) :
    ∃ B C : ℝ, 0 < B ∧ 0 ≤ C ∧
      (∀ M : Surface n, (∀ x, M.h x ∈ Icc a b) → |zeta μ ϕ M| ≤ B) ∧
      ∀ {M N : Surface n}, (∀ x, M.h x ∈ Icc a b) → (∀ x, N.h x ∈ Icc a b) →
      ∀ δ ∈ Icc (0:ℝ) 1, (∀ x, M.h x ≤ (1+δ) * N.h x) →
      (∀ x, N.h x ≤ (1+δ) * M.h x) → dist (zeta μ ϕ M) (zeta μ ϕ N) ≤ C * δ := by
  have hb := ha.trans_le hab
  obtain ⟨m,hm,hM⟩ := uniform_moment d P ha hab
  obtain ⟨D,hD,hd⟩ := moment_change μ P ha hab
  obtain ⟨A,hA,hp⟩ := lipschitz_on_segment (a:=1) (b:=2) one_pos
    (g:=fun z => z^(n+1)) (contDiffOn_id.pow _)
  let V := (2*b)^(n+1)
  let B := ((n:ℝ)+1) * V / m
  have hV : 0 < V := by unfold V; positivity
  have hB : 0 < B := by unfold B; positivity
  have hz (M : Surface n) (h : ∀ x, M.h x ∈ Icc a b) : zeta μ ϕ M ∈ Icc 0 B :=
    ⟨(div_pos (mul_pos (by positivity) (volume_positive M)) (hm.trans_le (hM M h))).le,
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left
        (vol_upper hb (fun x => (h x).2)) (by positivity)) hm (hM M h)⟩
  let C := (((n:ℝ)+1)*V*A + B*D) / m
  have hu {M N : Surface n} (h : ∀ x, M.h x ∈ Icc a b) (k : ∀ x, N.h x ∈ Icc a b)
      (δ : ℝ) (hδ : δ ∈ Icc (0:ℝ) 1)
      (p : ∀ x, M.h x ≤ (1+δ)*N.h x) (q : ∀ x, N.h x ≤ (1+δ)*M.h x) :
      zeta μ ϕ M - zeta μ ϕ N ≤ C * δ := by
    have hg := hp (1+δ) ⟨le_add_of_nonneg_right hδ.1,by linarith [hδ.2]⟩ 1
      ⟨le_rfl,one_le_two⟩
    rw [one_pow,add_sub_cancel_left,abs_of_nonneg hδ.1] at hg
    have hv : vol M.K - vol N.K ≤ V * (A*δ) := by
      calc
        _ ≤ ((1+δ)^(n+1)-1) * vol N.K := by linarith only [dilate_volume hδ.1 p]
        _ ≤ A*δ * V := mul_le_mul ((le_abs_self _).trans hg)
          (vol_upper hb (fun x => (k x).2)) (volume_positive _).le (mul_nonneg hA hδ.1)
        _ = _ := mul_comm _ _
    have hl := mul_le_mul (hd h k δ hδ.1 p q) (hz N k).2 (hz N k).1 (mul_nonneg hD hδ.1)
    have he := div_mul_cancel₀ (((n:ℝ)+1)*vol N.K) (hm.trans_le (hM N k)).ne'
    change zeta μ ϕ N * moment μ ϕ N = _ at he
    have hf := div_mul_cancel₀ (((n:ℝ)+1)*vol M.K) (hm.trans_le (hM M h)).ne'
    change zeta μ ϕ M * moment μ ϕ M = _ at hf
    apply le_of_mul_le_mul_right _ (hm.trans_le (hM M h))
    have hC : 0 ≤ C := by unfold C; positivity
    have he' : (C * δ) * m = (((n:ℝ)+1)*V*A + B*D) * δ := by
      unfold C
      field_simp
    apply le_trans _ (mul_le_mul_of_nonneg_left (hM M h) (mul_nonneg hC hδ.1))
    rw [he']
    linarith only [he,hf,hl,mul_le_mul_of_nonneg_left hv (show 0 ≤ (n:ℝ)+1 by positivity)]
  refine ⟨B,C,hB,by unfold C; positivity,
    fun M h => (abs_of_nonneg (hz M h).1).trans_le (hz M h).2,?_⟩
  intro M N h k δ hδ p q
  rw [Real.dist_eq]
  exact abs_sub_le_iff.mpr ⟨hu h k δ hδ p q,hu k h δ hδ q p⟩

end Orlicz.Nonlocal
