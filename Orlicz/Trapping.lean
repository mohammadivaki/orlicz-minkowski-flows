import Orlicz.Gradient
import Orlicz.IntervalLength
import Orlicz.Exit

/-! # The neighborhood of one subsequential limit

We use the length estimate up to the first exit time. If the flow
leaves the neighborhood after arbitrarily late visits to the limit,
the supports at the exit times have a smooth subsequential limit.
The estimate against every test function identifies it with the
original limit, contrary to the distance at the first exit.
-/

noncomputable section
open Set Filter Topology MeasureTheory
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace Orlicz.Path
variable {n : ℕ} {ϕ Φ : ℝ → ℝ} {μ : Measure (Directions n)} {f : Profile n}
variable {X : Path n} {L : Surface n} {t : ℕ → ℝ}

theorem close_on_tail (K : X.Precompact) (hs : ContinuousOn X.h (Ici 0))
    (ht : Tendsto t atTop atTop) (hk : X.Converges atTop t L)
    {δ T : ℝ} (hδ : 0 < δ) (hT : 0 ≤ T)
    {F : ℝ → ℝ} (hF : Tendsto F atTop (𝓝 0))
    (hl : ∀ ψ, ∃ m : ℝ, ∀ x y, T ≤ x → x ≤ y →
      (∀ z ∈ Icc x y, dist (X.h z) L.h ≤ δ) →
      test ψ (X.M x) - m * F x ≤ test ψ (X.M y)) :
    ∀ᶠ z in atTop, dist (X.h z) L.h ≤ δ := by
  by_contra! h
  have hh : Tendsto (fun i => X.h (t i)) atTop (𝓝 L.h) :=
    supp_cont.continuousAt.tendsto.comp hk.2.1
  obtain ⟨a,ha⟩ := eventually_atTop.mp ((ht.eventually (eventually_ge_atTop T)).and
    (hh.eventually (Metric.ball_mem_nhds _ hδ)))
  let s (i : ℕ) := t (i+a)
  have hj : Tendsto (fun i => i+a) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_add_right _ _) tendsto_id
  have hst : Tendsto s atTop atTop := ht.comp hj
  have hsT (i) : T ≤ s i := (ha _ (Nat.le_add_left _ _)).1
  have hb (i : ℕ) := first_exit (g := fun z => dist (X.h z) L.h)
    (continuous_dist.comp_continuousOn (hs.prodMk continuousOn_const)) (hT.trans (hsT i))
    (Metric.mem_ball.mp (ha _ (Nat.le_add_left a i)).2) (frequently_atTop.mp h (s i))
  choose b hsb hd hI using hb
  obtain ⟨M,j,hj',hM⟩ := K b (tendsto_atTop_mono hsb hst)
  have hm (ψ : Profile n) : test ψ L ≤ test ψ M := by
    obtain ⟨m,hm⟩ := hl ψ
    have hu := (test_limit (M := X.M ∘ t) hk.2.1 ψ).comp (hj.comp hj'.tendsto_atTop)
    have hv := test_limit (M := X.M ∘ b ∘ j) hM.2.1 ψ
    have hw := (hF.comp (hst.comp hj'.tendsto_atTop)).const_mul m
    simpa only [mul_zero,sub_zero] using le_of_tendsto_of_tendsto (hu.sub hw) hv
      (Eventually.of_forall fun i => hm _ _ (hsT (j i)) (hsb (j i)) (hI (j i)))
  have he (ψ : Profile n) : test ψ M = test ψ L := by
    apply le_antisymm _ (hm ψ)
    simpa only [test,neg_apply,neg_mul,integral_neg,neg_le_neg_iff] using hm (-ψ)
  have heq : M.K.innerSupportFun = L.K.innerSupportFun := test_ext he
  have heh : M.h = L.h := ContinuousMap.ext fun u => congrFun heq u.val
  have hf : Tendsto (fun i => X.h (b (j i))) atTop (𝓝 M.h) :=
    supp_cont.continuousAt.tendsto.comp hM.2.1
  rw [heh] at hf
  obtain ⟨i,hi⟩ := (hf.eventually (Metric.ball_mem_nhds _ hδ)).exists
  exact (hd (j i)).not_lt (Metric.mem_ball.mp hi)

end Orlicz.Path
