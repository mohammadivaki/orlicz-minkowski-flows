import Orlicz.NormalizedMaximal
import ParabolicCurvature.LabelsExtension
import ChristoffelMinkowski.LabelFlowBootstrap

/-! # The support equation with a prescribed continuous coefficient

The local parabolic input prescribes a continuous function η of time.
The solutions have continuous spatial derivatives of all orders. We
prove the regularity in time required for (2.1) after identifying η
with the normalization factor.
-/

noncomputable section

open Set Filter Topology MeasureTheory ConvexBody
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace Orlicz.Nonlocal

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000

variable {n : ℕ} {a b t T U : ℝ} {μ : Measure (Directions n)} {f : Profile n}
    {ϕ : ℝ → ℝ} {Y Z : ℝ → Surface n} {u : Directions n} {M N : Surface n}
    {η ξ : C(Icc (0:ℝ) T,ℝ)}

open LabelFlow Continuation Newton

def supportPath (Y : ℝ → Surface n) (t : ℝ) := Spherical.extend (Y t).h

/-- A solution of the local equation with a prescribed coefficient η.
No time derivatives of η are required. -/
structure Forced (f : Profile n) (ϕ : ℝ → ℝ) (T : ℝ)
    (η : C(Icc (0:ℝ) T,ℝ)) (Y : ℝ → Surface n) : Prop where
  positive : 0 < T
  spatial : Mixed 0 T (offZero n) (supportPath Y)
  equation : ∀ t (ht : t ∈ Icc 0 T), ∀ x, HasDerivWithinAt (fun z => (Y z).h x)
    (velocity f ϕ (Y t) (η ⟨t,ht⟩) x) (Icc 0 T) t

def Bounded (a b T : ℝ) (Y : ℝ → Surface n) : Prop :=
  ∀ t ∈ Icc 0 T, ∀ x, (Y t).h x ∈ Icc a b ∧ (Y t).σ x ≤ b

/-- Uniform short-time solvability of a local scalar parabolic equation
with a bounded continuous lower order coefficient. The bounds on the
supports and area densities are fixed before the coefficient bound.
The lifetime may shrink when this last bound increases. -/
def LocalSolvability (f : Profile n) (ϕ : ℝ → ℝ) : Prop :=
  ∀ (L : Surface n) (S : ℕ → Surface n), SmoothLimit atTop S L →
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ ∀ B : ℝ, 0 < B →
      ∃ U : ℝ, 0 < U ∧ ∃ᶠ i in atTop, ∀ T ∈ Ioc 0 U, ∀ η : C(Icc (0:ℝ) T,ℝ), ‖η‖ ≤ B →
        ∃ Y, Forced f ϕ T η Y ∧ Bounded a b T Y ∧ Y 0 = S i

@[simp] theorem supportPath_value (Y : ℝ → Surface n) (t : ℝ) (x : Directions n) :
    supportPath Y t x.val = (Y t).h x := extend_dir _ _

@[simp] theorem density_value (Y : ℝ → Surface n) (t : ℝ) (x : Directions n) :
    ambientDensity n (supportPath Y t) x.val = (Y t).σ x := by
  rw [ambientDensity_dir]
  have hp : PrincipalRadii (fun u : Directions n => supportPath Y t u.val)
      x ((Y t).radii x) := by
    simp only [supportPath_value]
    exact (Y t).principal x
  exact (Newton.density_eq n (Y t).extend_smooth hp).trans ((Y t).density x)

theorem supportPath_radial (Y : ℝ → Surface n) (t : ℝ) (x : Ambient n) (hx : x ∈ offZero n) :
    supportPath Y t x = ‖x‖ * (Y t).h ⟨unit x,unit_mem hx⟩ := by
  rw [supportPath,Spherical.extend,dite_eq_right (show x ≠ 0 from hx)]
  rfl

variable {m : ℕ∞}

theorem projected_support (h : Mixed m T (offZero n) (supportPath Y)) :
    Mixed m T (offZero n) (fun t x => supportPath Y t (unit x)) :=
  h.precomp (offZero_open n) (unit_on n) (unit_in n)

theorem projected_positive (Y : ℝ → Surface n) (t : ℝ) (x : Ambient n) (hx : x ∈ offZero n) :
    0 < supportPath Y t (unit x) :=
  by rw [show unit x = (⟨unit x,unit_mem hx⟩ : Directions n).val from rfl,supportPath_value]
     exact (Y t).pos _

variable [IsFiniteMeasure μ]

/-- Joint regularity of all spatial derivatives through order m in time
yields regularity through the same order for the multiplier. -/
theorem zeta_regular (hT : 0 < T) (d : Datum f μ) (P : Speed ϕ)
    (h : Mixed m T (offZero n) (supportPath Y)) :
    ContDiffOn ℝ m (fun t => zeta μ ϕ (Y t)) (Icc 0 T) := by
  have hN := sphere_integral hT ((density_mixed h n).mul h)
  have he (t : ℝ) : (∫ x : Directions n, ambientDensity n (supportPath Y t) x.val *
      supportPath Y t x.val ∂area n) = ((n:ℝ)+1) * vol (Y t).K := by
    simp only [density_value,supportPath_value]
    rw [← support_integral,(Y t).integrate]
  simp_rw [he] at hN
  have hm : ContDiffOn ℝ ∞ (fun z => z / ϕ z) (Ioi 0) :=
    contDiffOn_id.div P.smooth (fun z hz => (P.pos _ hz).ne')
  have hh := (projected_support h).comp isOpen_Ioi hm
    (fun t _ x hx => projected_positive Y t x hx)
  have hD := Convex.contDiffOn_integral_smul_of_contDiffOn
    (F := (fun t x => supportPath Y t (unit x) / ϕ (supportPath Y t (unit x))).uncurry)
    (μ:=μ) (integrable_const (1:ℝ))
    (continuous_subtypeVal (p:=fun x => x ∈ Metric.sphere (0:Ambient n) 1))
    (convex_Icc 0 T) (uniqueDiffOn_Icc hT)
    (UniqueDiffOn.prod (uniqueDiffOn_Icc hT) (offZero_open n).uniqueDiffOn)
    hh.joint (fun _ ht x => ⟨ht,offZero_dir x⟩)
  have hD' : ContDiffOn ℝ m (fun t => moment μ ϕ (Y t)) (Icc 0 T) := by
    have hu (x : Directions n) : unit x.val = x.val := by simp [unit]
    simpa only [one_smul,Function.uncurry,hu,supportPath_value,moment] using hD
  let _ := d.openPos
  exact hN.div hD' (fun t _ => (moment_pos (μ:=μ) P (Y t)).ne')


/-- The extension of the normal speed homogeneous of degree one. -/
def extendedRate (μ : Measure (Directions n)) (f : Profile n) (ϕ : ℝ → ℝ)
    (Y : ℝ → Surface n) (t : ℝ) (x : Ambient n) :=
  let h := supportPath Y t (unit x)
  ‖x‖ * (Paper.radial f (unit x) * h * ϕ h * ambientDensity n (supportPath Y t) (unit x) -
    zeta μ ϕ (Y t) * h)

theorem extendedRate_regular (hT : 0 < T) (d : Datum f μ) (P : Speed ϕ)
    (h : Mixed m T (offZero n) (supportPath Y)) :
    Mixed m T (offZero n) (extendedRate μ f ϕ Y) := by
  have hn : Mixed m T (offZero n) (fun _ x => ‖x‖) :=
    Mixed.fixed (offZero_open n) (fun _ hx => (contDiffAt_norm ℝ hx).contDiffWithinAt)
  have hf : Mixed m T (offZero n) (fun _ x => Paper.radial f (unit x)) :=
    Mixed.fixed (offZero_open n) (fun x hx =>
      ((Paper.smooth_iff.mp d.smooth ⟨_,unit_mem hx⟩).comp (f:=unit) x
        (unit_smooth hx)).contDiffWithinAt)
  have hs := projected_support h
  have hp := hs.comp isOpen_Ioi P.smooth (fun t _ x hx => projected_positive Y t x hx)
  have hz := Mixed.time (offZero_open n) (zeta_regular hT d P h)
  exact hn.mul ((((hf.mul hs).mul hp).mul (radial_density h n)).sub (hz.mul hs))

/-- Once η agrees with the normalization, the equation yields an
additional time derivative at each stage. -/
theorem Forced.slab (H : Forced f ϕ T η Y) (d : Datum f μ) (P : Speed ϕ)
    (he : ∀ t : Icc (0:ℝ) T, η t = zeta μ ϕ (Y t.val)) :
    Slab μ f ϕ T Y := by
  have hd (t) (ht : t ∈ Icc 0 T) (u : Directions n) :
      HasDerivWithinAt (fun z => (Y z).h u) (rate μ f ϕ (Y t) u) (Icc 0 T) t := by
    have hh := H.equation t ht u
    rw [he ⟨t,ht⟩] at hh
    exact hh
  have hr (t) (ht : t ∈ Icc 0 T) (x : Ambient n) (hx : x ∈ offZero n) :
      HasDerivWithinAt (fun z => supportPath Y z x)
        (extendedRate μ f ϕ Y t x) (Icc 0 T) t := by
    let u : Directions n := ⟨_,unit_mem hx⟩
    rw [extendedRate,show unit x = u.val from rfl,Paper.radial_val,supportPath_value,
      density_value]
    simp_rw [supportPath_radial Y _ x hx]
    exact (hd t ht u).const_mul _
  have hs (m : ℕ) : Mixed m T (offZero n) (supportPath Y) := by
    induction m with
    | zero => exact H.spatial
    | succ m ih =>
      rw [Nat.cast_succ]
      exact Mixed.step H.positive ih (extendedRate_regular H.positive d P ih) hr
  have hj (t) (ht : t ∈ Icc 0 T) (x : Directions n) :
      ContDiffWithinAt ℝ ∞ (supportPath Y).uncurry (Icc 0 T ×ˢ univ) (t,x.val) := by
    apply contDiffWithinAt_infty.mpr
    intro m
    have hJ : ContDiffOn ℝ m (supportPath Y).uncurry (Icc 0 T ×ˢ offZero n) := by
      simpa using (hs m).joint
    apply (hJ (t,x.val) ⟨ht,offZero_dir x⟩).mono_of_mem_nhdsWithin
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    exact ⟨Prod.snd ⁻¹' offZero n,
      continuous_snd.continuousAt.preimage_mem_nhds ((offZero_open n).mem_nhds (offZero_dir x)),
      fun _ h => ⟨h.2.1,h.1⟩⟩
  obtain ⟨g,hg,hg'⟩ := ParabolicCurvature.Analysis.reflect_left H.positive hj
  exact ⟨H.positive,⟨g,fun _ ht => hg' ht.1,hg⟩,fun t ht x =>
    (hd t (Ico_subset_Icc_self ht) x).mono Ico_subset_Icc_self⟩

end Orlicz.Nonlocal
