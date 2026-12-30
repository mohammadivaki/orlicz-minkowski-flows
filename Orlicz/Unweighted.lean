import Orlicz.Motion

/-! # The unweighted integral in Section 3.2

The upper support bound controls the factor multiplying the dissipation.
Along a smoothly convergent subsequence the squared normal speeds converge
uniformly. Their integrals tend to zero. Hence the limiting speed vanishes.
-/

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace Orlicz
variable {n : ℕ} {ϕ : ℝ → ℝ} {μ : Measure (Directions n)} {f : Profile n}

private theorem cancel_weight {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (z : ℝ) :
    z^2 = x * y * (1 / x * (z^2 / y)) := by
  field_simp

/-- The C⁰ estimates and (3.4) or (3.5) yield a sequence of times along
which the unweighted integral of the squared speed tends to zero. -/
theorem Path.unweighted {X : Path n} [IsFiniteMeasure μ] (d : Datum f μ) (P : Speed ϕ)
    (B : X.Controlled) {t : ℕ → ℝ} (ht : ∀ i, t i ∈ X.D)
    (hj : Tendsto (X.J μ f ϕ ∘ t) atTop (𝓝 0)) :
    Tendsto (fun i => ∫ u, X.v f ϕ (t i) u ^ 2 ∂area n) atTop (𝓝 0) := by
  obtain ⟨a,b,ha,_,hb⟩ := B
  let W := fun x : Directions n × ℝ => f x.1 * (x.2 * ϕ x.2)
  have hc : ContinuousOn W (univ ×ˢ Icc a b) :=
    (f.continuous.comp continuous_fst).continuousOn.mul (continuous_snd.continuousOn.mul
      (P.smooth.continuousOn.comp continuous_snd.continuousOn (fun x hx => ha.trans_le hx.2.1)))
  obtain ⟨C,hC⟩ := (isCompact_univ.prod isCompact_Icc).exists_bound_of_continuousOn hc
  apply squeeze_zero (fun i => integral_nonneg (fun _ => sq_nonneg _)) _
    (show Tendsto (fun i => C * X.J μ f ϕ (t i)) atTop (𝓝 0) by
      simpa only [mul_zero, Function.comp_apply] using hj.const_mul C)
  intro i
  let M := X.M (t i)
  let v := X.v f ϕ (t i)
  have hv : Continuous v := P.vcont M (X.η (t i))
  have hi : Continuous (fun u => 1 / f u * (v u ^ 2 / (M.h u * ϕ (M.h u)))) :=
    (continuous_const.div f.continuous (fun u => (d.pos u).ne')).mul
      ((hv.pow 2).div (M.h.continuous.mul (P.comp M))
        (fun u => (mul_pos (M.pos u) (P.pos _ (M.pos u))).ne'))
  change (∫ u, v u ^ 2 ∂area n) ≤ C * dissipation μ ϕ M v
  rw [dissipation,d.integrate,← integral_const_mul]
  apply integral_mono (cint (hv.pow 2)) (cint (continuous_const.mul hi))
  intro u
  have hw : f u * (M.h u * ϕ (M.h u)) ≤ C :=
    (le_abs_self _).trans (hC (u,M.h u) ⟨mem_univ _,(hb (⟨t i,ht i⟩,u)).1⟩)
  have hf := d.pos u
  have hw' : 0 < M.h u * ϕ (M.h u) := mul_pos (M.pos u) (P.pos _ (M.pos u))
  have hn := mul_nonneg (one_div_pos.mpr hf).le (div_nonneg (sq_nonneg (v u)) hw'.le)
  exact (cancel_weight hf hw' (v u)).le.trans (mul_le_mul_of_nonneg_right hw hn)

/-- Pass the unweighted integral to the limit. The spherical area measure
is positive on every nonempty open set. -/
theorem unweighted_zero [IsFiniteMeasure μ] (d : Datum f μ) (P : Speed ϕ)
    {L : Surface n} {γ : ℝ} {M : ℕ → Surface n} {η : ℕ → ℝ} {a : ℝ} (ha : 0 < a)
    (hk : Tendsto (fun i => (M i).K) atTop (𝓝 L.K))
    (hs : Tendsto (fun i => (M i).σ) atTop (𝓝 L.σ)) (he : Tendsto η atTop (𝓝 γ))
    (hp : ∀ i u, a ≤ (M i).h u)
    (hv : Tendsto (fun i => ∫ u, (velocity f ϕ (M i) (η i) u)^2 ∂area n) atTop (𝓝 0)) :
    dissipation μ ϕ L (velocity f ϕ L γ) = 0 := by
  let G : C(ℝ,ℝ) := ⟨fun s => ϕ (max a s),
    P.smooth.continuousOn.comp_continuous (continuous_const.max continuous_id)
      (fun s => ha.trans_le (le_max_left a s))⟩
  let F (z : Profile n × Profile n × ℝ) : Profile n :=
    (f * z.1 * G.comp z.1 * z.2.1 - ContinuousMap.const _ z.2.2 * z.1)^2
  have hc : Continuous F := by
    have cg : Continuous (fun z : Profile n × Profile n × ℝ => G.comp z.1) :=
      G.continuous_postcomp.comp continuous_fst
    have ce : Continuous (fun z : Profile n × Profile n × ℝ =>
        (ContinuousMap.const (Directions n) z.2.2 : Profile n)) := by
      apply ContinuousMap.continuous_of_continuous_uncurry
      exact continuous_fst.snd.snd
    exact ((((continuous_const.mul continuous_fst).mul cg).mul continuous_snd.fst).sub
      (ce.mul continuous_fst)).pow 2
  have hf (B : Surface n) (r : ℝ) (hb : ∀ u, a ≤ B.h u) :
      (∫ u, F (B.h,B.σ,r) u ∂area n) = ∫ u, velocity f ϕ B r u ^ 2 ∂area n := by
    apply integral_congr_ae
    refine ae_of_all _ fun u => ?_
    simp [F, G, max_eq_right (hb u), velocity]
  have hh : Tendsto (fun i => (M i).h) atTop (𝓝 L.h) := supp_cont.continuousAt.tendsto.comp hk
  have hl (u) : a ≤ L.h u := ge_of_tendsto
    ((continuous_eval_const u).continuousAt.tendsto.comp hh) (Eventually.of_forall fun i => hp i u)
  have hz : (∫ u, velocity f ϕ L γ u ^ 2 ∂area n) = 0 := by
    rw [← hf L γ hl]
    exact tendsto_nhds_unique (((Approx.integral_cont (area n)).continuousAt.tendsto.comp
      (hc.continuousAt.tendsto.comp (hh.prodMk_nhds (hs.prodMk_nhds he)))).congr
        (fun i => hf _ _ (hp i))) hv
  have hv' : Continuous (fun u => velocity f ϕ L γ u ^ 2) := (P.vcont (f:=f) L γ).pow 2
  rw [integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) (cint hv'),
    hv'.ae_eq_iff_eq (area n) continuous_zero, funext_iff] at hz
  rw [dissipation,d.integrate]
  have hzero (u) : velocity f ϕ L γ u ^ 2 = 0 := hz u
  simp only [hzero,zero_div,mul_zero,integral_zero]

end Orlicz
