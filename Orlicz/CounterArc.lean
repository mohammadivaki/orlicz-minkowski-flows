import Orlicz.CounterTrack

/-! # The entire arc of smooth subsequential limits -/

noncomputable section
open Set Filter Topology MeasureTheory ConvexBody
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace Orlicz.Counter
set_option maxHeartbeats 600000
variable {ε a T D : ℝ} {F : ℝ → Pair} {X : Path 2} {m : ℕ} {x y : ℕ → ℝ}

/-- The different angles give different translated bodies. -/
theorem arc_injective (ε : ℝ) (ha : a < Real.pi/2) :
    InjOn (Hp ε 0) (Icc (-a) a) := by
  let u : Directions 2 := ⟨e (Real.pi/2),by simp [norm_e]⟩
  have he (θ : ℝ) : Hp ε 0 θ u = H ε u + R*Real.sin θ := by
    simp [Hp,real_inner_smul_left,coordinates,u,e]
  intro θ hθ φ hφ hh
  have hi := DFunLike.congr_fun hh u
  rw [he,he] at hi
  have hf := Icc_subset_Icc (neg_le_neg ha.le) ha.le
  exact Real.strictMonoOn_sin.injOn (hf hθ) (hf hφ)
    (mul_left_cancel₀ (by norm_num [R] : R ≠ 0) (add_left_cancel hi))

theorem Tracks.no_limit (A : Tracks X ε a T x y) (ha : 0 < a) (ha' : a < Real.pi/2) :
    ¬ ∃ L, SmoothLimit atTop X.M L := by
  rintro ⟨L,hL⟩
  have he (θ : ℝ) (hθ : θ ∈ Icc (-a) a) : L.h = Hp ε 0 θ := by
    obtain ⟨t,ht,_,hu⟩ := A.visit ha hθ
    exact ContinuousMap.ext fun u => tendsto_nhds_unique ((smooth_value hL u).comp ht) (hu u)
  have hl := left_mem_Icc.mpr (neg_le_self ha.le)
  have hr := right_mem_Icc.mpr (neg_le_self ha.le)
  have h := arc_injective ε ha' hl hr ((he _ hl).symm.trans (he _ hr))
  linarith

/-- The smooth limit supports are precisely the specified translates.
Every one occurs along times tending to infinity on this same path. -/
structure LimitArc (X : Path 2) (f : Profile 2) (ϕ : ℝ → ℝ) (ε a : ℝ) : Prop where
  positive : 0 < a
  distinct : InjOn (Hp ε 0) (Icc (-a) a)
  reaches : ∀ θ ∈ Icc (-a) a, ∃ L, L.h = Hp ε 0 θ ∧ X.Cluster f ϕ L 1
  only : ∀ (t : ℕ → ℝ), Tendsto t atTop atTop → (∀ i, 0 ≤ t i) →
    ∀ b : Directions 2 → ℝ, (∀ u, Tendsto (fun i => X.h (t i) u) atTop (𝓝 (b u))) →
      ∃ θ ∈ Icc (-a) a, ∀ u, b u = Hp ε 0 θ u
  fails : ¬ ∃ L, SmoothLimit atTop X.M L

theorem Tracks.arc (A : Tracks X ε a T x y) (ha : 0 < a) (ha' : a < Real.pi/2)
    (hε : Small ε) (hF : Perturbation F) (hn : X.Local) (hd : X.D = Ici 0)
    (hc : X.Precompact) : LimitArc X (f ε) (speed F) ε a :=
  ⟨ha,arc_injective ε ha',fun _ hθ => A.reaches ha hε hF hn hd hc hθ,
    fun _ ht ht₀ _ hl => A.only ha ht ht₀ hl,A.no_limit ha ha'⟩

end Orlicz.Counter
