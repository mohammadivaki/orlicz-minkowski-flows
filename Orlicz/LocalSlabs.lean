import Orlicz.LocalJet
noncomputable section
open Set Filter Topology MeasureTheory ConvexBody
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
namespace Orlicz
variable {n : ℕ}
open ParabolicCurvature ParabolicCurvature.Analysis ParabolicCurvature.Evolution
namespace Scalar
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 650000

variable {f : Profile n} {ϕ : ℝ → ℝ} {P : Point n → ℝ}

variable {M : Surface n} {T U t : ℝ} {u w : ℝ → Ambient n → ℝ}

structure Slab (P : Point n → ℝ) (M : Surface n) (T : ℝ) (u : ℝ → Ambient n → ℝ) : Prop where
  positive : 0 < T
  init : u 0 = Analysis.normalize M.K.innerSupportFun
  flow : Analysis.Flow P (rootDomain n) (Icc 0 T) u

/-- The union of the existence intervals. -/
def domain (P : Point n → ℝ) (M : Surface n) : Set ℝ :=
  {z | ∃ T u, Slab P M T u ∧ z ∈ Ico 0 T}

theorem domain_convex (P : Point n → ℝ) (M : Surface n) : Convex ℝ (domain P M) := by
  apply Set.OrdConnected.convex
  constructor
  intro x hx y hy z hz
  obtain ⟨_,_,_,hx⟩ := hx
  obtain ⟨T,u,H,hy⟩ := hy
  exact ⟨T,u,H,hx.1.trans hz.1,hz.2.trans_lt hy.2⟩

theorem Slab.consistent (E : Operator f ϕ P) (H : Slab P M T u) (J : Slab P M U w)
    (ht : t ∈ Ico 0 T) (hu : t ∈ Ico 0 U) : u t = w t := by
  have ht' : Icc (0:ℝ) t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2.le
  have hu' : Icc (0:ℝ) t ⊆ Icc 0 U := Icc_subset_Icc_right hu.2.le
  have F : Analysis.Flow P (rootDomain n) (Icc 0 t) u :=
    H.flow.restrict ht' (fun _ _ => rfl)
  have G : Analysis.Flow P (rootDomain n) (Icc 0 t) w :=
    J.flow.restrict hu' (fun _ _ => rfl)
  exact F.unique G (rootDomain_open n) E.smooth E.elliptic (H.init.trans J.init.symm)
    (right_mem_Icc.mpr ht.1)

theorem Slab.radii (H : Slab P M T u) (ht : t ∈ Ico 0 T) {N : Surface n}
    (he : ∀ x : Directions n, N.h x = u t x.val) (x : Directions n) :
    Radii (data (u t) x.val) (N.radii x) := by
  have hp : PrincipalRadii (fun y : Directions n => u t y.val) x (N.radii x) := by
    rw [← show ⇑N.h = fun y : Directions n => u t y.val from funext he]
    exact N.principal x
  obtain ⟨e,he,hf⟩ := Newton.principal_form (H.flow.smooth (Ico_subset_Icc_self ht)) hp
  refine ⟨hp.1,e,he,?_⟩
  rw [← hf]
  funext i j
  exact Short.state_form (u t) _ _ _ (he.normal i) (he.normal j)

theorem Slab.deriv (E : Operator f ϕ P) (H : Slab P M T u)
    {Y : ℝ → Surface n} (he : ∀ z ∈ Ico 0 T, ∀ x : Directions n, (Y z).h x = u z x.val)
    (ht : t ∈ Ico 0 T) (x : Directions n) :
    HasDerivWithinAt (fun z => (Y z).h x) (velocity f ϕ (Y t) 1 x) (domain P M) t := by
  obtain ⟨hz,hd⟩ := H.flow.eqn t (Ico_subset_Icc_self ht) x
  rw [E.value _ hz _ (H.radii ht (he t ht) x) (unit_norm x)] at hd
  change HasDerivWithinAt _ (Paper.radial f x.val * u t x.val * ϕ (u t x.val) *
    pk n ((Y t).radii x) - u t x.val) _ _ at hd
  rw [Paper.radial_val,← he t ht x,(Y t).density x] at hd
  have h := (hd.mono Ico_subset_Icc_self).congr (fun z h => he z h x) (he t ht x)
  rw [velocity,one_mul]
  apply h.mono_of_mem_nhdsWithin
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht.2)] with y hy hy'
  obtain ⟨_,_,_,h⟩ := hy
  exact ⟨h.1,hy'⟩

end Scalar
end Orlicz
