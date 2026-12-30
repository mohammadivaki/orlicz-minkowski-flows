import Orlicz.CounterUniqueness
import Orlicz.CounterConstruction

/-! # The arc depends only on the initial support

Any pointwise limit, even one given initially as an arbitrary real-valued
function on the sphere, belongs to the arc. Each point of the arc occurs
as a smooth limit for every solution with the chosen initial support.
-/

noncomputable section
open Set Filter Topology ConvexBody
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace Orlicz.Counter
variable {X Y : Path 2} {ε a : ℝ} {M : Surface 2} {F : ℝ → Pair}
    {f₀ : Profile 2} {ϕ : ℝ → ℝ}

theorem LimitArc.no_pointwise (A : LimitArc X f₀ ϕ ε a) :
    ¬ ∃ b : Directions 2 → ℝ, ∀ u, Tendsto (fun t => X.h t u) atTop (𝓝 (b u)) := by
  rintro ⟨b,hb⟩
  have he (θ : ℝ) (hθ : θ ∈ Icc (-a) a) (u) : Hp ε 0 θ u = b u := by
    obtain ⟨L,hL,_,_,t,ht,_,h,_⟩ := A.reaches θ hθ
    rw [← hL]
    exact tendsto_nhds_unique (smooth_value h.1 u) ((hb u).comp ht)
  have hl := left_mem_Icc.mpr (neg_le_self A.positive.le)
  have hr := right_mem_Icc.mpr (neg_le_self A.positive.le)
  have heq := A.distinct hl hr (ContinuousMap.ext fun u => (he _ hl u).trans (he _ hr u).symm)
  linarith [A.positive]

theorem LimitArc.transfer (A : LimitArc X f₀ ϕ ε a) (dx : X.D = Ici 0)
    (hy : Y.Local) (dy : Y.D = Ici 0) (hh : ∀ t, 0 ≤ t → Y.h t = X.h t)
    (hf : ¬ ∃ L, SmoothLimit atTop Y.M L) : LimitArc Y f₀ ϕ ε a := by
  refine ⟨A.positive,A.distinct,?_,?_,hf⟩
  · intro θ hθ
    obtain ⟨L,hL,h₁,h₂,t,ht,h₀,⟨hs,hk,hσ⟩,_⟩ := A.reaches θ hθ
    rw [dx] at h₀
    have hm (i) : t i ∈ Y.D := by rw [dy]; exact h₀ i
    have hc (i) : (Y.M (t i)).K = (X.M (t i)).K :=
      eq_iff_forall_innerSupportFun_sphere_eq.mpr fun u => DFunLike.congr_fun (hh _ (h₀ i)) u
    have ha (i) : (Y.M (t i)).σ = (X.M (t i)).σ := equal_density (hh _ (h₀ i))
    refine ⟨L,hL,h₁,h₂,t,ht,hm,⟨?_,?_,?_⟩,
      tendsto_const_nhds.congr (fun i => (hy _ (hm i)).symm)⟩
    · intro k
      simpa only [Function.comp_apply,hc] using hs k
    · simpa only [Function.comp_apply,hc] using hk
    · simpa only [Function.comp_apply,ha] using hσ
  · intro t ht h₀ b hb
    exact A.only t ht h₀ b fun u => (hb u).congr fun i => DFunLike.congr_fun (hh _ (h₀ i)) u

theorem Example.all_limits (E : Example ε a F M X) (hi : Y.h 0 = M.h)
    (hn : Y.Local) (hd : Y.D = Ici 0) (W : Y.GeometricFlow (f ε) (speed F)) :
    (∀ t, 0 ≤ t → Y.h t = X.h t) ∧ LimitArc Y (f ε) (speed F) ε a := by
  obtain ⟨V⟩ := E.embedding
  obtain ⟨hs,he⟩ := geometric_scalar hd hn W
  have hh := same_support (f_smooth E.small) (f_pos E.small) (speed_smooth E.perturbation)
    E.local_eq E.global V hn hd W (hi.trans (congrArg Surface.h E.initial.symm))
  exact ⟨hh,E.arc.transfer E.global hn hd hh (E.obstruction Y hi hn hd hs he)⟩

end Orlicz.Counter
