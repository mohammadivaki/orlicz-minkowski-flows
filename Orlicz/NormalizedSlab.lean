import Orlicz.PrincipalMatrix
import Orlicz.LocalCompact
noncomputable section
open Set Filter Topology MeasureTheory ConvexBody
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
namespace Orlicz
variable {n : ℕ}
variable {ϕ Φ : ℝ → ℝ} {μ : Measure (Directions n)} {f : Profile n}

namespace Nonlocal
variable {M : Surface n} {Y Z : ℝ → Surface n} {T U a : ℝ}


def rate (μ : Measure (Directions n)) (f : Profile n) (ϕ : ℝ → ℝ) (M : Surface n) :=
  velocity f ϕ M (zeta μ ϕ M)

theorem rate_eq {L : Surface n} (h : M.K = L.K) : rate μ f ϕ M = rate μ f ϕ L := by
  have hh : M.h = L.h := congrArg supp h
  have hs : M.σ = L.σ := by
    ext x
    obtain ⟨e,he,_⟩ := Newton.principal_form M.extend_smooth
      (show PrincipalRadii (fun u : Directions n => Spherical.extend M.h u.val) x (M.radii x)
        from by simp only [extend_dir]; exact M.principal x)
    have h₁ := (M.matrix_values x e he).1
    rw [hh] at h₁
    exact h₁.symm.trans (L.matrix_values x e he).1
  funext u
  unfold rate velocity zeta moment
  rw [h,hh,hs]

structure Slab (μ : Measure (Directions n)) (f : Profile n) (ϕ : ℝ → ℝ)
    (T : ℝ) (Y : ℝ → Surface n) : Prop where
  positive : 0 < T
  smooth : ∃ g : ℝ → Ambient n → ℝ,
    (∀ t ∈ Ico 0 T, g t = Spherical.extend (Y t).h) ∧
    ∀ t ∈ Ico 0 T, ∀ x : Directions n, ContDiffAt ℝ ∞ g.uncurry (t,x.val)
  equation : ∀ t ∈ Ico 0 T, ∀ u, HasDerivWithinAt (fun z => (Y z).h u)
    (rate μ f ϕ (Y t) u) (Ico 0 T) t

/-- Agreement of smooth solutions on the intersection of their time intervals. -/
def Unique (μ : Measure (Directions n)) (f : Profile n) (ϕ : ℝ → ℝ) :=
  ∀ {T U Y Z}, Slab μ f ϕ T Y → Slab μ f ϕ U Z → (Y 0).K = (Z 0).K →
    ∀ t ∈ Ico 0 T, t ∈ Ico 0 U → (Y t).K = (Z t).K

theorem Slab.shift (H : Slab μ f ϕ T Y) (ha : a ∈ Ico 0 T) :
    Slab μ f ϕ (T-a) (fun t => Y (a+t)) := by
  have hm : MapsTo (fun t => a+t) (Ico 0 (T-a)) (Ico 0 T) :=
    fun t ht => ⟨add_nonneg ha.1 ht.1,by linarith [ht.2]⟩
  obtain ⟨g,hg,hc⟩ := H.smooth
  refine ⟨sub_pos.mpr ha.2,⟨fun t => g (a+t),fun _ ht => hg _ (hm ht),?_⟩,?_⟩
  · intro t ht x
    exact (hc _ (hm ht) x).comp (f := fun z : ℝ × Ambient n => (a+z.1,z.2)) (t,x.val)
      ((contDiffAt_const.add contDiffAt_fst).prodMk contDiffAt_snd)
  intro t ht u
  simpa [Function.comp_def] using! (H.equation _ (hm ht) u).scomp t
    ((hasDerivAt_id' t).const_add a).hasDerivWithinAt hm

end Nonlocal
end Orlicz
