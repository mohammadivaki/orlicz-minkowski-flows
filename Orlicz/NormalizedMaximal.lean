import Orlicz.NormalizedSlab
noncomputable section
open Set Filter Topology MeasureTheory ConvexBody
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
namespace Orlicz
variable {n : ℕ}
variable {ϕ Φ : ℝ → ℝ} {μ : Measure (Directions n)} {f : Profile n}

namespace Nonlocal
variable {M : Surface n} {Y Z : ℝ → Surface n} {T U a : ℝ}


variable {X : Path n}

/-- Short-time existence with a common lifetime along a subsequence
of any smoothly convergent sequence of strictly convex initial data. -/
def ShortTime (μ : Measure (Directions n)) (f : Profile n) (ϕ : ℝ → ℝ) : Prop :=
  ∀ (L : Surface n) (S : ℕ → Surface n), SmoothLimit atTop S L →
    ∃ U : ℝ, 0 < U ∧ ∃ᶠ i in atTop, ∃ Y, Slab μ f ϕ U Y ∧ Y 0 = S i

theorem ShortTime.start (A : ShortTime μ f ϕ) (M : Surface n) :
    ∃ T Y, Slab μ f ϕ T Y ∧ Y 0 = M := by
  have h : SmoothLimit atTop (fun _ : ℕ => M) M := by
    intro k s hs
    exact Eventually.of_forall fun _ _ _ => mem_uniformity_of_eq hs rfl
  obtain ⟨U,_,hf⟩ := A M _ h
  obtain ⟨i,hi⟩ := hf.exists
  exact ⟨U,hi⟩

def domain (μ : Measure (Directions n)) (f : Profile n) (ϕ : ℝ → ℝ) (M : Surface n) : Set ℝ :=
  {t | ∃ T Y, Slab μ f ϕ T Y ∧ Y 0 = M ∧ t ∈ Ico 0 T}

theorem domain_convex : Convex ℝ (domain μ f ϕ M) := by
  apply Set.OrdConnected.convex
  constructor
  rintro x ⟨_,_,_,_,hx⟩ y ⟨T,Y,H,h,hy⟩ z hz
  exact ⟨T,Y,H,h,hx.1.trans hz.1,hz.2.trans_lt hy.2⟩

structure Maximal (μ : Measure (Directions n)) (f : Profile n) (ϕ : ℝ → ℝ)
    (M : Surface n) (X : Path n) : Prop where
  start : X.M 0 = M
  interval : X.D = domain μ f ϕ M
  normal : X.Normalized μ ϕ
  agree : ∀ {T Y}, Slab μ f ϕ T Y → Y 0 = M → ∀ t ∈ Ico 0 T, (X.M t).K = (Y t).K

theorem maximal (A : ShortTime μ f ϕ) (B : Unique μ f ϕ) (M : Surface n) :
    ∃ X, Maximal μ f ϕ M X := by
  obtain ⟨T,Y,H,h⟩ := A.start M
  have hz : (0:ℝ) ∈ domain μ f ϕ M := ⟨T,Y,H,h,le_rfl,H.positive⟩
  have hp (t : ℝ) : ∃ L : Surface n, (t = 0 → L = M) ∧ ∀ {U Z}, Slab μ f ϕ U Z →
      Z 0 = M → t ∈ Ico 0 U → L.K = (Z t).K := by
    by_cases h₀ : t = 0
    · subst t
      exact ⟨M,fun _ => rfl,fun _ h _ => congrArg Surface.K h.symm⟩
    by_cases ht : t ∈ domain μ f ϕ M
    · obtain ⟨R,W,J,hW,hR⟩ := ht
      exact ⟨W t,fun he => (h₀ he).elim,fun K hZ hu =>
        B J K (congrArg Surface.K (hW.trans hZ.symm)) t hR hu⟩
    exact ⟨M,fun _ => rfl,fun {U Z} K hZ hu => (ht ⟨U,Z,K,hZ,hu⟩).elim⟩
  choose Z hZ using hp
  have hd : domain μ f ϕ M ⊆ Ici 0 := by
    rintro z ⟨_,_,_,_,hz⟩
    exact hz.1
  let X : Path n := ⟨domain μ f ϕ M,hz,hd,domain_convex,Z,fun t => zeta μ ϕ (Z t)⟩
  exact ⟨X,(hZ 0).1 rfl,rfl,fun _ _ => rfl,fun K hW t ht => (hZ t).2 K hW ht⟩

theorem Maximal.smooth (H : Maximal μ f ϕ M X) : X.SmoothTime := by
  intro t ht
  rw [H.interval] at ht
  obtain ⟨R,W,K,hW,hR⟩ := ht
  obtain ⟨g,hg,hc⟩ := K.smooth
  refine ⟨R,hR.2,?_,g,?_,hc⟩
  · rw [H.interval]
    exact fun _ h => ⟨R,W,K,hW,h⟩
  · intro r hr
    rw [hg r hr,show X.h r = (W r).h from congrArg supp (H.agree K hW r hr)]

theorem Maximal.equation (H : Maximal μ f ϕ M X) :
    ∀ t ∈ X.D, ∀ x, HasDerivWithinAt (fun z => X.h z x) (X.v f ϕ t x) X.D t := by
  intro t ht x
  unfold Path.v
  rw [H.normal _ ht]
  rw [H.interval] at ht
  obtain ⟨R,W,K,hW,hR⟩ := ht
  change HasDerivWithinAt _ (rate μ f ϕ (X.M t) x) _ _
  rw [rate_eq (H.agree K hW t hR)]
  have he (z) (hz : z ∈ Ico 0 R) : X.h z x = (W z).h x :=
    DFunLike.congr_fun (congrArg supp (H.agree K hW z hz)) x
  apply ((K.equation t hR x).congr he (he _ hR)).mono_of_mem_nhdsWithin
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hR.2)] with y hy hy'
  exact ⟨X.times hy,hy'⟩

end Nonlocal
end Orlicz
