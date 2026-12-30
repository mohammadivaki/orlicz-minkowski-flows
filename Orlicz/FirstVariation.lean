import Orlicz.Motion
import Orlicz.ApproxVariation
import ChristoffelMinkowski.SpacePath

/-! # The two first variations in Lemma 3.2

In the entropy derivative the sign is determined by the primitive. For the
volume derivative we differentiate the degree n area density on the space of
smooth support functions with the norm of order two. Symmetry of the linearization
follows by integrating the divergence of the Newton tensor on the sphere.
-/

noncomputable section
namespace Orlicz

open Set Filter Topology MeasureTheory ConvexBody
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

variable {n : ℕ} {X : Path n} {s : ℝ} {μ : Measure (Directions n)}
  {f : Profile n} {ϕ Φ : ℝ → ℝ}

def Primitive (ϕ Φ : ℝ → ℝ) (s : ℝ) :=
  ∀ z, 0 < z → HasDerivAt Φ (s * (1 / ϕ z)) z

theorem Primitive.cont {s : ℝ} (h : Primitive ϕ Φ s) : ContinuousOn Φ (Ioi 0) :=
  fun z hz => (h z hz).continuousAt.continuousWithinAt

/-- Differentiation under the integral sign in (3.3), including at time zero. -/
theorem entropy_derivative [IsFiniteMeasure μ] (P : Speed ϕ) (Q : Primitive ϕ Φ s)
    (ch : Continuous X.height)
    (cv : Continuous (fun x : X.Points => X.v f ϕ x.1.val x.2))
    (eqn : ∀ t ∈ X.D, ∀ u, HasDerivWithinAt (fun z => X.h z u) (X.v f ϕ t u) X.D t) :
    ∀ t ∈ X.D, HasDerivWithinAt (X.E μ Φ) (s * flux μ ϕ (X.M t) (X.v f ϕ t)) X.D t := by
  let F (t : ℝ) : Profile n := ⟨fun u => Φ (X.h t u),
    Q.cont.comp_continuous (X.h t).continuous (fun u => (X.M t).pos u)⟩
  let G (t : ℝ) : Profile n := ⟨fun u => s * (X.v f ϕ t u / ϕ (X.h t u)),
    continuous_const.mul ((P.vcont (f := f) (X.M t) (X.η t)).div (P.comp (X.M t))
      (fun u => (P.pos _ ((X.M t).pos u)).ne'))⟩
  have hc : Continuous (fun t : X.D => G t.val) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    have hcϕ : Continuous (fun x : X.Points => ϕ (X.height x)) :=
      P.smooth.continuousOn.comp_continuous ch (fun x => (X.M x.1.val).pos x.2)
    exact continuous_const.mul (cv.div hcϕ
      (fun x => (P.pos _ ((X.M x.1.val).pos x.2)).ne'))
  have he (t : ℝ) (ht : t ∈ X.D) (u : Directions n) :
      HasDerivWithinAt (fun z => F z u) (G t u) X.D t := by
    apply ((Q _ ((X.M t).pos u)).comp_hasDerivWithinAt t (eqn _ ht u)).congr_deriv
    change s * (1 / ϕ (X.h t u)) * X.v f ϕ t u = s * (X.v f ϕ t u / ϕ (X.h t u))
    ring
  intro t ht
  have h := derivative_of_pointwise X.interval F G hc he t ht
  apply ((integrate μ).hasFDerivAt.comp_hasDerivWithinAt t h).congr_deriv
  exact integral_const_mul s (fun u => X.v f ϕ t u / ϕ (X.h t u))

/-- Joint smoothness of the homogeneous extensions on each finite subinterval,
with smooth extension across time zero. -/
def Path.SmoothTime (X : Path n) : Prop :=
  ∀ t ∈ X.D, ∃ T : ℝ, t < T ∧ Ico 0 T ⊆ X.D ∧
    ∃ g : ℝ → Ambient n → ℝ, (∀ r ∈ Ico 0 T, g r = Spherical.extend (X.h r)) ∧
      ∀ r ∈ Ico 0 T, ∀ u : Directions n, ContDiffAt ℝ ∞ g.uncurry (r, u.val)

/-- At each time the determinant of the radii of curvature equals the order n
area density in the support function space. -/
theorem Path.presented {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : SupportSpace E n n) {x : E} {t : ℝ} (h : A.S x = X.h t) :
    Prescribed n (A.S x) (X.M t).σ := by
  rw [h]
  exact fun u => ⟨(X.M t).radii u, (X.M t).principal u, (X.M t).density u⟩

theorem Path.pairing_volume {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : SupportSpace E n n) {x : E} {t : ℝ} (h : A.S x = X.h t) :
    pairing (area n) (A.S x) (A.P x) = ((n : ℝ) + 1) * X.V t := by
  rw [A.prescribed _ _ (Path.presented A h), h, ← support_integral, (X.M t).integrate]
  apply integral_congr_ae
  exact Eventually.of_forall fun _ => mul_comm _ _

/-- The factor 1/f cancels in the first variation. -/
theorem pairing_velocity (d : Datum f μ) (M : Surface n) (v : Directions n → ℝ) :
    pairing (area n) v M.σ = variation μ f M v := by
  rw [variation, d.integrate]
  apply integral_congr_ae
  refine Eventually.of_forall fun u => ?_
  have h := (d.pos u).ne'
  change v u * M.σ u = 1 / f u * (f u * M.σ u * v u)
  field_simp

set_option maxHeartbeats 600000 in
/-- The Newton tensor is divergence free. Its Green identity interchanges
the support function and the normal velocity. Euler's identity then contributes
the remaining n copies of the integral of the normal velocity. -/
theorem Path.volume_on {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : SupportSpace E n n) (d : Datum f μ)
    (eqn : ∀ t ∈ X.D, ∀ u, HasDerivWithinAt (fun z => X.h z u) (X.v f ϕ t u) X.D t)
    {t T : ℝ} (ht : t ∈ Ico 0 T) (hD : Ico 0 T ⊆ X.D)
    {x : ℝ → E} (hx : DifferentiableAt ℝ x t) (hs : ∀ r ∈ Ico 0 T, A.S (x r) = X.h r) :
    HasDerivWithinAt X.V (variation μ f (X.M t) (X.v f ϕ t)) X.D t := by
  have h₀ := hs t ht
  have hpre := Path.presented A h₀
  obtain ⟨L, hL, ⟨N⟩⟩ := A.newton (x t) ⟨_, hpre⟩
    ⟨0, fun u => by rw [h₀, inner_zero_left, sub_zero]; exact (X.M t).pos u⟩
  have hv : ⇑(A.S (deriv x t)) = X.v f ϕ t := by
    funext u
    have h₁ := (ContinuousMap.evalCLM ℝ u).hasFDerivAt.comp_hasDerivAt t
      (A.S.hasFDerivAt.comp_hasDerivAt t hx.hasDerivAt)
    apply (uniqueDiffOn_Ico 0 T t ht).eq_deriv _
      _ ((eqn t (hD ht) u).mono hD)
    exact h₁.hasDerivWithinAt.congr (fun r hr => DFunLike.congr_fun (hs _ hr).symm u)
      (DFunLike.congr_fun h₀.symm u)
  have h := mixed_first_variation (area n) hx.hasDerivAt hL (A.homogeneous (x t))
    N.symmetricVariation
  rw [hv, A.prescribed _ _ hpre, pairing_velocity d] at h
  have h' := (h.div_const ((n : ℝ) + 1)).hasDerivWithinAt (s := X.D)
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [mul_div_cancel_left₀ _ hn] at h'
  have he (r : ℝ) (hr : r ∈ Ico 0 T) :
      X.V r = pairing (area n) (A.S (x r)) (A.P (x r)) / ((n : ℝ) + 1) := by
    rw [Path.pairing_volume A (hs _ hr), mul_div_cancel_left₀ _ hn]
  apply h'.congr_of_eventuallyEq _ (he t ht)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht.2)]
    with r hr hrt using he r ⟨X.times hr, hrt⟩

theorem volume_derivative (hn : 0 < n) (d : Datum f μ) (H : X.SmoothTime)
    (eqn : ∀ t ∈ X.D, ∀ u, HasDerivWithinAt (fun z => X.h z u) (X.v f ϕ t u) X.D t) :
    ∀ t ∈ X.D, HasDerivWithinAt X.V (variation μ f (X.M t) (X.v f ϕ t)) X.D t := by
  intro t ht
  obtain ⟨T, htT, hD, g, hg, hc⟩ := H t ht
  obtain ⟨x, hx, hs⟩ := Space.lift_path (s := X.h) hg hc
  have h : t ∈ Ico 0 T := ⟨X.times ht, htT⟩
  exact Path.volume_on (Space.model n n hn) d eqn h hD (hx _ h) hs

theorem Path.SmoothTime.height_cont (H : X.SmoothTime) : Continuous X.height := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨T, ht, _, g, hg, hc⟩ := H x.1.val x.1.prop
  let ψ := fun y : X.Points => (y.1.val, y.2.val)
  have hcψ : Continuous ψ :=
    (continuous_subtypeVal.comp continuous_fst).prodMk (continuous_subtypeVal.comp continuous_snd)
  have h : ContinuousAt (g.uncurry ∘ ψ) x :=
    (hc x.1.val ⟨X.times x.1.prop, ht⟩ x.2).continuousAt.comp (f := ψ) hcψ.continuousAt
  apply h.congr_of_eventuallyEq
  filter_upwards [((continuous_subtypeVal.comp continuous_fst).tendsto x).eventually
    (gt_mem_nhds ht)] with y hy
  change X.h y.1.val y.2 = g y.1.val y.2.val
  rw [hg _ ⟨X.times y.1.prop, hy⟩, extend_dir]

theorem Path.SmoothTime.velocity_cont (H : X.SmoothTime)
    (eqn : ∀ t ∈ X.D, ∀ u, HasDerivWithinAt (fun z => X.h z u) (X.v f ϕ t u) X.D t) :
    Continuous (fun x : X.Points => X.v f ϕ x.1.val x.2) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨T, ht, hD, g, hg, hc⟩ := H x.1.val x.1.prop
  have he (z : ℝ) (hz : z ∈ Ico 0 T) (u : Directions n) : X.h z u = g z u.val := by
    rw [hg _ hz, extend_dir]
  let ψ := fun y : X.Points => (y.1.val, y.2.val)
  have hcψ : Continuous ψ :=
    (continuous_subtypeVal.comp continuous_fst).prodMk (continuous_subtypeVal.comp continuous_snd)
  have h : ContinuousAt ((Space.dt g).uncurry ∘ ψ) x :=
    (Space.smooth_dt (hc x.1.val ⟨X.times x.1.prop, ht⟩ x.2)).continuousAt.comp (f := ψ) hcψ.continuousAt
  apply h.congr_of_eventuallyEq
  filter_upwards [((continuous_subtypeVal.comp continuous_fst).tendsto x).eventually
    (gt_mem_nhds ht)] with y hy
  have hy' : y.1.val ∈ Ico 0 T := ⟨X.times y.1.prop, hy⟩
  have hd := Space.has_dt ((hc y.1.val hy' y.2).differentiableAt (by simp))
  apply (uniqueDiffOn_Ico 0 T y.1.val hy').eq_deriv _
    ((eqn _ y.1.prop y.2).mono hD)
  exact hd.hasDerivWithinAt.congr (fun z hz => he z hz y.2) (he _ hy' y.2)

theorem entropy_derivative_smooth [IsFiniteMeasure μ] (H : X.SmoothTime)
    (P : Speed ϕ) (Q : Primitive ϕ Φ s)
    (eqn : ∀ t ∈ X.D, ∀ u, HasDerivWithinAt (fun z => X.h z u) (X.v f ϕ t u) X.D t) :
    ∀ t ∈ X.D, HasDerivWithinAt (X.E μ Φ) (s * flux μ ϕ (X.M t) (X.v f ϕ t)) X.D t :=
  entropy_derivative P Q H.height_cont (H.velocity_cont eqn) eqn

end Orlicz
