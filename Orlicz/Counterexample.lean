import Orlicz.CounterAllLimits
import Orlicz.CounterTime

/-! # A counterexample to full convergence in Theorem 2.3

For one prescribed embedding in dimension two, the smooth subsequential
limits are precisely the translates in the arc below. The support function
of the solution does not even converge pointwise on the sphere.
-/

noncomputable section
open Set Filter Topology
open scoped NNReal ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace Orlicz

/-- The limiting support at angle θ. The three coordinates in Lean are numbered from zero. -/
theorem Counter.arc_formula (ε θ : ℝ) (u : Directions 2) :
    Counter.Hp ε 0 θ u = 1 + ε * (u.val 1 * (u.val 2)^2) +
      (1/4) * (Real.cos θ * u.val 0 + Real.sin θ * u.val 1) := by
  simp only [Counter.Hp,ContinuousMap.coe_mk,real_inner_smul_left,Counter.e_inner,
    add_zero,Counter.R,Counter.H,Counter.Hext,Counter.cubic]

/-- The initial hypersurface is fixed before the choice of a global solution.
The whole arc occurs for every such solution. -/
theorem theorem_2_3_counterexample :
    ∃ (f : Profile 2) (ϕ : ℝ → ℝ) (M : Surface 2) (Z : C(Directions 2,Ambient 2))
      (ν : Directions 2 → Directions 2) (X : Path 2) (ε a : ℝ),
      Paper.Smooth f ∧ (∀ u, 0 < f u) ∧ Speed ϕ ∧ SeparatedLimits f ϕ ∧
      Tendsto (fun s => s^2 * ϕ s) atTop (𝓝 0) ∧
      Tendsto (fun s => s^2 * ϕ s) (𝓝[>] 0) atTop ∧
      InitialEmbedding M Z ν ∧ X.M 0 = M ∧ X.Local ∧ X.D = Ici 0 ∧
      Nonempty (X.Evolution f ϕ) ∧ X.StartsAt f ϕ Z ν ∧
      0 < ε ∧ 0 < a ∧ a < Real.pi / 2 ∧ Counter.LimitArc X f ϕ ε a ∧
      (¬ Path.GradientInequality (dataMeasure f) f ϕ (fromOne ϕ)) ∧
      ∀ Y : Path 2, Y.Local → Y.D = Ici 0 → Y.StartsAt f ϕ Z ν →
        (∀ t, 0 ≤ t → Y.h t = X.h t) ∧ Counter.LimitArc Y f ϕ ε a ∧
        (¬ ∃ b : Directions 2 → ℝ, ∀ u, Tendsto (fun t => Y.h t u) atTop (𝓝 (b u))) ∧
        ¬ ∃ L, SmoothLimit atTop Y.M L := by
  have ha : (0 : ℝ≥0) < 1/2 := by norm_num
  have hb : (1/2 : ℝ≥0) < 1 := by norm_num
  obtain ⟨ε,a,F,M,X,hε,ha',E⟩ :=
    Counter.construction ha hb (Counter.Time.time_maps ha hb)
  obtain ⟨Z,ν,I,hX,hf⟩ := E.prescribed
  refine ⟨Counter.f ε,Counter.speed F,M,Z,ν,X,ε,a,Counter.f_smooth E.small,
    Counter.f_pos E.small,Counter.speed_smooth E.perturbation,Counter.separated E.small F,
    Counter.large F,Counter.small F,I,E.initial,E.local_eq,E.global,E.scalar,hX,hε,
    E.arc.positive,ha',E.arc,E.no_gradient_inequality,?_⟩
  intro Y hn hd hY
  obtain ⟨V,hZ,hν⟩ := hY
  have hi : Y.h 0 = M.h := by rw [← V.support 0 le_rfl,hZ,I.support]
  obtain ⟨hh,hA⟩ := E.all_limits hi hn hd V
  exact ⟨hh,hA,hA.no_pointwise,hf Y hn hd ⟨V,hZ,hν⟩⟩

/-- The conclusion of the geometric convergence theorem with the extra
gradient inequality removed is false, already for n = 2. -/
theorem theorem_2_3_full_convergence_false :
    ¬ ∀ (f : Profile 2) (ϕ : ℝ → ℝ), Paper.Smooth f → (∀ u, 0 < f u) →
      Speed ϕ → SeparatedLimits f ϕ →
      ∀ (M : Surface 2) (Z : C(Directions 2,Ambient 2)) (ν : Directions 2 → Directions 2),
        InitialEmbedding M Z ν →
        ∃ X : Path 2, X.M 0 = M ∧ X.Local ∧ X.D = Ici 0 ∧ X.StartsAt f ϕ Z ν ∧
          ∃ L, Stationary f ϕ L 1 ∧ SmoothLimit atTop X.M L := by
  intro H
  obtain ⟨f,ϕ,M,Z,ν,_,_,_,hf,hp,hϕ,hS,_,_,I,_,_,_,_,_,_,_,_,_,_,h⟩ :=
    theorem_2_3_counterexample
  obtain ⟨Y,_,hn,hd,hY,L,_,hL⟩ := H f ϕ hf hp hϕ hS M Z ν I
  exact (h Y hn hd hY).2.2.2 ⟨L,hL⟩

/-- The support equation and its full set of limits, written in coordinates.
Every displayed translate occurs in the smooth topology. Any pointwise
subsequential limit must be one of these translates. -/
theorem theorem_2_3_limit_set :
    ∃ (f : Profile 2) (ϕ : ℝ → ℝ) (X : Path 2) (ε a : ℝ),
      Paper.Smooth f ∧ (∀ u, 0 < f u) ∧ Speed ϕ ∧
      Tendsto (fun s => s^2 * ϕ s) atTop (𝓝 0) ∧
      Tendsto (fun s => s^2 * ϕ s) (𝓝[>] 0) atTop ∧
      0 < ε ∧ 0 < a ∧ a < Real.pi / 2 ∧ X.D = Ici 0 ∧ X.SmoothTime ∧
      (∀ t : ℝ, 0 ≤ t → ∀ u, HasDerivWithinAt (fun s => X.h s u)
        (X.h t u * (f u * ϕ (X.h t u) * (X.M t).σ u - 1)) (Ici 0) t) ∧
      (∀ θ ∈ Icc (-a) a, ∃ L : Surface 2,
        (∀ u : Directions 2, L.h u = 1 + ε * (u.val 1 * (u.val 2)^2) +
          (1/4) * (Real.cos θ * u.val 0 + Real.sin θ * u.val 1)) ∧
        Stationary f ϕ L 1 ∧ ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧
          (∀ i, 0 ≤ t i) ∧ SmoothLimit atTop (X.M ∘ t) L) ∧
      (∀ (t : ℕ → ℝ), Tendsto t atTop atTop → (∀ i, 0 ≤ t i) →
        ∀ b : Directions 2 → ℝ, (∀ u, Tendsto (fun i => X.h (t i) u) atTop (𝓝 (b u))) →
          ∃ θ ∈ Icc (-a) a, ∀ u : Directions 2,
            b u = 1 + ε * (u.val 1 * (u.val 2)^2) +
              (1/4) * (Real.cos θ * u.val 0 + Real.sin θ * u.val 1)) ∧
      ¬ ∃ b : Directions 2 → ℝ, ∀ u, Tendsto (fun t => X.h t u) atTop (𝓝 (b u)) := by
  obtain ⟨f,ϕ,_,_,_,X,ε,a,hf,hp,hϕ,_,hl,hs,_,_,hn,hd,⟨E⟩,_,hε,ha,ha',A,_⟩ :=
    theorem_2_3_counterexample
  refine ⟨f,ϕ,X,ε,a,hf,hp,hϕ,hl,hs,hε,ha,ha',hd,E.smooth,?_,?_,?_,A.no_pointwise⟩
  · intro t ht u
    have hm : t ∈ X.D := by rw [hd]; exact ht
    have h := E.equation t hm u
    have he : X.v f ϕ t u = X.h t u * (f u * ϕ (X.h t u) * (X.M t).σ u - 1) := by
      rw [Path.v,velocity,hn t hm,Path.h]
      ring
    rwa [he,hd] at h
  · intro θ hθ
    obtain ⟨L,hL,_,hstat,t,ht,h₀,h,_⟩ := A.reaches θ hθ
    rw [hd] at h₀
    exact ⟨L,fun u => (DFunLike.congr_fun hL u).trans (Counter.arc_formula ε θ u),
      hstat,t,ht,h₀,h.1⟩
  · intro t ht h₀ b hb
    obtain ⟨θ,hθ,he⟩ := A.only t ht h₀ b hb
    exact ⟨θ,hθ,fun u => (he u).trans (Counter.arc_formula ε θ u)⟩

end Orlicz
