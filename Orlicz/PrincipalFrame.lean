import Orlicz.FirstVariation
noncomputable section
open Set Filter Topology MeasureTheory ConvexBody
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
namespace Orlicz
variable {n : ℕ}
variable {ϕ Φ : ℝ → ℝ} {μ : Measure (Directions n)} {f : Profile n}

open Homotopy
namespace Path

variable (X : Path n)

def basis (x : X.Points) := ((X.M x.1.val).principal x.2).2.choose

def axis (x : X.Points) (i : Fin n) : Directions n :=
  ⟨(X.basis x i).val,by
    rw [Metric.mem_sphere,dist_zero_right]
    exact (X.basis x).norm_eq_one i⟩

theorem axis_normal (x : X.Points) (i : Fin n) : ⟪x.2.val,(X.axis x i).val⟫ = 0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_right.mp (X.basis x i).prop

def geodesic (x : X.Points) (i : Fin n) (t : ℝ) : X.Points :=
  (x.1,circle x.2 (X.axis x i) (X.axis_normal x i) t)

open Classical in
def shift (x : X.Points) (s : ℝ) : X.Points :=
  (if h : x.1.val+s ∈ X.D then ⟨x.1.val+s,h⟩ else x.1,x.2)

theorem subinterval {t : ℝ} (ht : t ∈ X.D) : Icc 0 t ⊆ X.D :=
  (X.interval.ordConnected).out X.start ht

theorem compact_past (t : X.D) : IsCompact {z : X.D | z.val ≤ t.val} := by
  rw [Subtype.isCompact_iff]
  have he : Subtype.val '' {z : X.D | z.val ≤ t.val} = Icc 0 t.val :=
    Set.ext fun z => ⟨by rintro ⟨w,hw,rfl⟩; exact ⟨X.times w.prop,hw⟩,
      fun hz => ⟨⟨z,X.subinterval t.prop hz⟩,hz.2,rfl⟩⟩
  rw [he]
  exact isCompact_Icc

def frame : Regularity.Frame n X.Points where
  top := inferInstance
  init := {z : X.D | z.val ≤ 0} ×ˢ univ
  slab y := {z : X.D | z.val ≤ y.1.val} ×ˢ univ
  start := (X.compact_past ⟨0,X.start⟩).prod isCompact_univ
  compact_slab y := (X.compact_past y.1).prod isCompact_univ
  mem y := ⟨show y.1.val ≤ y.1.val from le_rfl,mem_univ _⟩
  γ := X.geodesic
  τ := X.shift
  γ₀ := by intro x i; ext <;> simp [geodesic,circle]
  τ₀ := by intro x; simp [shift,x.1.prop]
  spatial_mem := fun _ _ hx _ _ => ⟨hx.1,mem_univ _⟩
  past := by
    intro y x hx _
    filter_upwards [self_mem_nhdsWithin] with s hs
    refine ⟨?_,mem_univ _⟩
    change (X.shift x s).1.val ≤ y.1.val
    unfold shift
    split
    · exact (add_le_of_nonpos_right (le_of_lt (show s < 0 from hs))).trans hx.1
    exact hx.1

theorem frame_initial (x : X.Points) (h : x ∈ X.frame.init) : x.1.val = 0 :=
  le_antisymm h.1 (X.times x.1.prop)

set_option maxHeartbeats 800000 in
theorem frame_radii (x : X.Points) (i : Fin n) :
    X.frame.H X.height x i = X.r x i - X.height x := by
  have hh := ((X.M x.1.val).principal x.2).2.choose_spec (X.axis x i) (X.axis_normal x i)
  have he : tangentVector x.2 (X.axis x i) (X.axis_normal x i) = X.basis x i := rfl
  change HasRadius _ _ _ _ (∑ j, X.r x j * ⟪X.basis x j,
    tangentVector x.2 (X.axis x i) (X.axis_normal x i)⟫ ^ 2) at hh
  rw [he] at hh
  simp only [OrthonormalBasis.inner_eq_ite,ite_pow,one_pow,zero_pow (by decide : 2 ≠ 0),
    mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at hh
  exact eq_sub_of_add_eq (Paper.radius_eq hh)

theorem frame_time {g : ℝ → Directions n → ℝ} {a : X.Points → ℝ}
    (hs : X.SmoothTime)
    (h : ∀ t (ht : t ∈ X.D) u, HasDerivWithinAt (fun z => g z u) (a (⟨t,ht⟩,u)) X.D t)
    (x : X.Points) :
    HasDerivWithinAt (fun s => g (X.shift x s).1.val x.2) (a x) (X.frame.side x) 0 := by
  obtain ⟨T,ht,hT,_⟩ := hs _ x.1.prop
  have he : ∀ᶠ s in 𝓝[X.frame.side x] (0:ℝ), x.1.val+s ∈ X.D := by
    have hu : ∀ᶠ s in 𝓝 (0:ℝ), x.1.val+s < T :=
      (continuous_const.add continuous_id).continuousAt.eventually
        (gt_mem_nhds (by simpa using ht : x.1.val + (0:ℝ) < T))
    by_cases hz : x ∈ X.frame.init
    · filter_upwards [self_mem_nhdsWithin,hu.filter_mono nhdsWithin_le_nhds] with s hss hst
      rw [Regularity.Frame.side,ite_eq_left hz] at hss
      exact hT ⟨add_nonneg (X.times x.1.prop) hss,hst⟩
    have hp : 0 < x.1.val := lt_of_not_ge (fun hl => hz ⟨hl,mem_univ _⟩)
    have hl : ∀ᶠ s in 𝓝 (0:ℝ), 0 < x.1.val+s :=
      (continuous_const.add continuous_id).continuousAt.eventually
        (lt_mem_nhds (by simpa using hp : 0 < x.1.val + (0:ℝ)))
    exact ((hl.and hu).mono fun _ h => hT ⟨h.1.le,h.2⟩).filter_mono nhdsWithin_le_nhds
  have hd := h x.1.val x.1.prop x.2
  have hh : HasDerivWithinAt (fun s => g (x.1.val+s) x.2) (a x)
      (X.frame.side x) 0 := by
    have h' : HasDerivWithinAt (fun z => g z x.2) (a x) X.D (x.1.val+0) := by simpa using hd
    simpa [Function.comp_def] using! h'.scomp (0:ℝ) ((hasDerivAt_id' (0:ℝ)).const_add x.1.val).hasDerivWithinAt
      (s := (fun s => x.1.val + s) ⁻¹' X.D) (fun _ hz => hz) |>.mono_of_mem_nhdsWithin
        (show (fun s => x.1.val + s) ⁻¹' X.D ∈ 𝓝[X.frame.side x] (0:ℝ) from he)
  apply hh.congr_of_eventuallyEq
  · filter_upwards [he] with s hsz using by simp [shift,hsz]
  simp [shift,x.1.prop]

end Path
end Orlicz
