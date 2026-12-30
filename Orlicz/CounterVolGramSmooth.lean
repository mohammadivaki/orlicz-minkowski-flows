import Orlicz.CounterVolGramBase
import Orlicz.CounterCapsSurface

/-! # Smoothness of the Gram matrix in the perturbation and translation parameters -/

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Orlicz.Counter

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 650000

open scoped RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

variable {ε x y : ℝ} {p : ℝ × ℝ}

theorem basis_zero (p : ℝ × ℝ) : basis p 0 = e p.2 := rfl
theorem basis_one (p : ℝ × ℝ) : basis p 1 =
    (R+p.1) • (!₂[-Real.sin p.2,Real.cos p.2,0] : Ambient 2) := rfl

theorem basis_inner_zero (p : ℝ × ℝ) (u : Ambient 2) :
    ⟪basis p 0,u⟫ = Real.cos p.2 * u 0 + Real.sin p.2 * u 1 := e_inner _ _

theorem basis_inner_one (p : ℝ × ℝ) (u : Ambient 2) :
    ⟪basis p 1,u⟫ = (R+p.1) * (-Real.sin p.2 * u 0 + Real.cos p.2 * u 1) := by
  rw [basis_one,real_inner_smul_left,coordinates]
  simp

theorem basis_smooth (i : Fin 2) : ContDiff ℝ ∞ (fun p => basis p i) := by
  let v : Ambient 2 := EuclideanSpace.single 0 1
  let w : Ambient 2 := EuclideanSpace.single 1 1
  fin_cases i
  · have he (p : ℝ × ℝ) : basis p 0 = Real.cos p.2 • v + Real.sin p.2 • w := by
      ext k
      fin_cases k <;> simp [basis_zero,e,v,w]
    change ContDiff ℝ ∞ (fun p => basis p 0)
    simp_rw [he]
    exact (contDiff_snd.cos.smul contDiff_const).add (contDiff_snd.sin.smul contDiff_const)
  · have he (p : ℝ × ℝ) : basis p 1 = (R+p.1) • (-Real.sin p.2 • v + Real.cos p.2 • w) := by
      ext k
      fin_cases k <;> simp [basis_one,v,w]
    change ContDiff ℝ ∞ (fun p => basis p 1)
    simp_rw [he]
    exact (contDiff_const.add contDiff_fst).smul
      ((contDiff_snd.sin.neg.smul contDiff_const).add (contDiff_snd.cos.smul contDiff_const))

theorem Hp_deriv_x (ε x y : ℝ) (u : Directions 2) :
    HasDerivAt (fun t => Hp ε t y u) ⟪basis (x,y) 0,u.val⟫ x := by
  simp only [Hp,ContinuousMap.coe_mk,real_inner_smul_left,basis_zero]
  simpa only [one_mul] using (((hasDerivAt_id' x).const_add R).mul_const
    ⟪e y,u.val⟫).const_add (H ε u)

theorem Hp_deriv_y (ε x y : ℝ) (u : Directions 2) :
    HasDerivAt (fun t => Hp ε x t u) ⟪basis (x,y) 1,u.val⟫ y := by
  simp only [Hp,ContinuousMap.coe_mk,real_inner_smul_left,e_inner,basis_inner_one]
  exact ((((Real.hasDerivAt_cos y).mul_const (u.val 0)).add
    ((Real.hasDerivAt_sin y).mul_const (u.val 1))).const_mul (R+x)).const_add (H ε u)

namespace Vol

def profile (z : ℝ × ℝ × ℝ) (u : Ambient 2) :=
  Hext z.1 u + ⟪(R+z.2.1) • basis z.2 0,u⟫

theorem profile_eq (ε : ℝ) (p : ℝ × ℝ) (u : Directions 2) :
    profile (ε,p) u.val = Hp ε p.1 p.2 u := rfl

theorem profile_smooth : ContDiff ℝ ∞ profile.uncurry := by
  have hh : ContDiff ℝ ∞ (Function.uncurry Hext) :=
    contDiff_const.add (contDiff_fst.mul (cubic_smooth.comp contDiff_snd))
  exact (hh.comp (contDiff_fst.fst.prodMk contDiff_snd)).add
    (((contDiff_const.add contDiff_fst.snd.fst).smul
      ((basis_smooth 0).comp contDiff_fst.snd)).inner ℝ contDiff_snd)

def gramEntry (i j : Fin 2) (z : ℝ × ℝ × ℝ) (u : Ambient 2) :=
  Newton.ambientDensity 2 (Hext z.1) u / profile z u *
    ⟪basis z.2 i,u⟫ * ⟪basis z.2 j,u⟫

theorem gramEntry_smooth (i j : Fin 2) (z : ℝ × ℝ × ℝ) (u : Ambient 2)
    (hu : 0 < profile z u) :
    ContDiffAt ℝ ∞ (gramEntry i j).uncurry (z,u) := by
  have hh : ContDiff ℝ ∞ (Function.uncurry Hext) :=
    contDiff_const.add (contDiff_fst.mul (cubic_smooth.comp contDiff_snd))
  have hg := Newton.smooth_ambientDensity (f:=Hext) (q:=z.1) (x:=u) 2 hh.contDiffAt
  have hd := hg.comp (f:=fun a : (ℝ × ℝ × ℝ) × Ambient 2 => (a.1.1,a.2)) (z,u)
    (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  exact ((hd.div profile_smooth.contDiffAt hu.ne').mul
    (((basis_smooth i).comp contDiff_fst.snd).contDiffAt.inner ℝ contDiffAt_snd)).mul
    (((basis_smooth j).comp contDiff_fst.snd).contDiffAt.inner ℝ contDiffAt_snd)

theorem gram_integral (i j : Fin 2) (z : ℝ × ℝ × ℝ)
    (h : ∀ u : Directions 2, 0 < profile z u.val) :
    Gram z.1 z.2 i j = ∫ u in Metric.sphere (0:Ambient 2) 1, gramEntry i j z u
      ∂Measure.map (fun v : Directions 2 => v.val) (area 2) := by
  let μ := Measure.map (fun v : Directions 2 => v.val) (area 2)
  have hc : ContinuousOn (gramEntry i j z) (Metric.sphere (0:Ambient 2) 1) := by
    intro u hu
    exact (((gramEntry_smooth i j z u (h ⟨u,hu⟩)).comp (f:=fun u => (z,u)) u
      (contDiffAt_const.prodMk contDiffAt_id)).continuousAt).continuousWithinAt
  have hm : MeasurableSet (Metric.sphere (0:Ambient 2) 1) := (isCompact_sphere _ _).measurableSet
  have ha : ∀ᵐ u ∂μ, u ∈ Metric.sphere (0:Ambient 2) 1 :=
    (ae_map_iff (measurable_subtypeVal.aemeasurable) hm).mpr
      (ae_of_all _ fun u => u.prop)
  have he := Measure.restrict_eq_self_of_ae_mem ha
  have hj : AEStronglyMeasurable (gramEntry i j z) μ := by
    have := hc.aestronglyMeasurable (μ:=μ) hm
    rwa [he] at this
  rw [he,integral_map measurable_subtypeVal.aemeasurable hj]
  simp only [Gram,Matrix.of_apply,weight,gramEntry,Newton.ambientDensity_dir]
  rfl

end Vol

open Vol

theorem gram_domain {z : ℝ × ℝ × ℝ} (h : ∀ u : Directions 2, 0 < profile z u.val) :
    ∃ D, IsOpen D ∧ z ∈ D ∧ ∀ x ∈ D, ∀ u : Directions 2, 0 < profile x u.val := by
  let S := Metric.sphere (0:Ambient 2) 1
  let O := {a | 0 < profile.uncurry a}
  have hh : {z} ×ˢ S ⊆ O := by
    rintro ⟨w,u⟩ ⟨hw,hu⟩
    change w = z at hw
    subst w
    exact h ⟨u,hu⟩
  have ho : IsOpen O := isOpen_lt continuous_const profile_smooth.continuous
  obtain ⟨D,V,hD,_,hz,hv,hd⟩ := generalized_tube_lemma (s:={z}) (t:=S)
    isCompact_singleton (isCompact_sphere _ _) ho hh
  exact ⟨D,hD,hz (mem_singleton _),fun x hx u => hd (a:=(x,u.val)) ⟨hx,hv u.prop⟩⟩

private theorem gram_integral_smooth (i j : Fin 2) {D : Set (ℝ × ℝ × ℝ)} (hD : IsOpen D)
    (h : ∀ z ∈ D, ∀ u : Directions 2, 0 < profile z u.val) :
    ContDiffOn ℝ ∞ (fun z : ℝ × ℝ × ℝ => Gram z.1 z.2 i j) D := by
  let S := Metric.sphere (0:Ambient 2) 1
  have hs : IsCompact S := isCompact_sphere _ _
  have hh : ContDiffOn ℝ ∞ (gramEntry i j).uncurry (D ×ˢ S) :=
    fun a ha => (gramEntry_smooth i j a.1 a.2 (h a.1 ha.1 ⟨a.2,ha.2⟩)).contDiffWithinAt
  let μ : Measure (Ambient 2) := Measure.map (fun v : Directions 2 => v.val) (area 2)
  have H := ContDiffOn.parametric_integral (μ:=μ) (f:=gramEntry i j) (𝕜:=ℝ)
    (n:=⊤) hD hs (s₀:=S) Subset.rfl hh (measure_ne_top μ S)
  exact H.congr fun z hz => gram_integral i j z (h z hz)

theorem Gram_smooth (h : ∀ u : Directions 2, 0 < Hp ε p.1 p.2 u) (i j : Fin 2) :
    ContDiffAt ℝ ∞ (fun z : ℝ × ℝ × ℝ => Gram z.1 z.2 i j) (ε,p) := by
  obtain ⟨D,hD,hz,hd⟩ := gram_domain (z:=(ε,p)) h
  exact (gram_integral_smooth i j hD hd).contDiffAt (hD.mem_nhds hz)

end Orlicz.Counter
