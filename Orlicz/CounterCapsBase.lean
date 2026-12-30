import Orlicz.LocalSupport
import Orlicz.Separation
import ChristoffelMinkowski.FamilyDensity
import ChristoffelMinkowski.DensityScale

/-! # The polynomial support and its translates on the two-sphere -/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace Orlicz.Counter

set_option maxHeartbeats 600000
set_option synthInstance.maxSize 1024

def R : ℝ := 1 / 4

def e (y : ℝ) : Ambient 2 := !₂[Real.cos y, Real.sin y, 0]

def cubic (u : Ambient 2) : ℝ := u 1 * (u 2) ^ 2
def Hext (ε : ℝ) (u : Ambient 2) : ℝ := 1 + ε * cubic u

theorem cubic_smooth : ContDiff ℝ ∞ cubic := by
  unfold cubic
  fun_prop

theorem Hext_smooth (ε : ℝ) : ContDiff ℝ ∞ (Hext ε) :=
  contDiff_const.add (contDiff_const.mul cubic_smooth)

def H (ε : ℝ) : Profile 2 :=
  ⟨fun u => Hext ε u.val, (Hext_smooth ε).continuous.comp continuous_subtypeVal⟩

def Hp (ε x y : ℝ) : Profile 2 :=
  ⟨fun u => H ε u + ⟪(R+x) • e y, u.val⟫,
    (H ε).continuous.add (continuous_const.inner continuous_subtypeVal)⟩

def deficit (ε x y : ℝ) (u : Directions 2) :=
  (R+x)*(1-⟪e y, u.val⟫) - ε * cubic u.val

theorem gext_smooth (ε : ℝ) : ContDiff ℝ ∞ (Newton.ambientDensity 2 (Hext ε)) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  have hh : ContDiff ℝ ∞ (Function.uncurry Hext) :=
    contDiff_const.add (contDiff_fst.mul (cubic_smooth.comp contDiff_snd))
  exact (Newton.smooth_ambientDensity (f := Hext) 2 (hh.contDiffAt (x := (ε,x)))).comp x
    (contDiffAt_const.prodMk contDiffAt_id)

def g (ε : ℝ) : Profile 2 :=
  ⟨Newton.density 2 (Hext ε), by
    simpa only [Function.comp_def, Newton.ambientDensity_dir] using
      (gext_smooth ε).continuous.comp (continuous_subtypeVal (p := (· ∈ Metric.sphere 0 1)))⟩

open Classical in
def f (ε : ℝ) : Profile 2 :=
  if h : ∀ u, 0 < g ε u then
    ⟨fun u => 1 / g ε u, continuous_const.div (g ε).continuous fun u => (h u).ne'⟩
  else 1

structure Small (ε : ℝ) : Prop where
  nonneg : 0 ≤ ε
  lt : 2*ε < R
  form : ∀ u v : Directions 2, 0 < Newton.form (Hext ε) u.val v.val v.val

def J (F : ℝ → Fin 2 → ℝ) (s : ℝ) := F (s-1-R) 0 + F (1-R-s) 1

def W (ε : ℝ) (F : ℝ → Fin 2 → ℝ) (x y : ℝ) :=
  ∫ u, g ε u * J F (Hp ε x y u) ∂area 2
