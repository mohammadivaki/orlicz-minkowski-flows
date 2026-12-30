import Orlicz.LocalJet
import Orlicz.ChristoffelConcavity

/-! # The polar support equation for (2.3)

At a point of the polar hypersurface the primal normal is the direction
of the position vector. The primal support h is the reciprocal of its
length. In particular ϕ(h) is independent of the polar support Hessian.
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open ParabolicCurvature ParabolicCurvature.Analysis ParabolicCurvature.Evolution

namespace Orlicz.Scalar

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 650000

variable {n : ℕ} {a b t T : ℝ} {f : Profile n} {ϕ : ℝ → ℝ}
    {P : Point n → ℝ} {s : Ambient n → ℝ} {u : ℝ → Ambient n → ℝ}

open Christoffel.PolarFlow
open DualSupport (Strict ray)
open Continuation (directionOf)


def geometricMean (r : Fin n → ℝ) : ℝ := normalizedSigma n r ^ ((n:ℝ)⁻¹)

theorem geometricMean_structure (hn : 0 < n) :
    Christoffel.Assumption51 (geometricMean (n:=n)) :=
  Christoffel.elementary hn le_rfl

theorem geometricMean_power (hn : 0 < n) {r : Fin n → ℝ} (hr : r ∈ gammaPlus n) :
    geometricMean r ^ n = pk n r := by
  have he : normalizedSigma n r = pk n r := by
    simp only [normalizedSigma,Nat.choose_self,Nat.cast_one,div_one]
    rfl
  rw [geometricMean,he,Real.rpow_inv_natCast_pow (pk_pos le_rfl hr).le hn.ne']

def baseSpeed (f : Profile n) : Point n → ℝ :=
  speed geometricMean n 1 (Paper.radial f)

def polarSpeed (f : Profile n) (ϕ : ℝ → ℝ) (z : Point n) : ℝ :=
  z.1.2.1 + ϕ (h z) * (baseSpeed f z - z.1.2.1)

theorem polarSmooth (hn : 0 < n) (hf : Paper.Smooth f) (hp : ∀ u, 0 < f u)
    (A : Orlicz.Speed ϕ) :
    ContDiffOn ℝ ∞ (polarSpeed f ϕ) (rootDomain n) := by
  intro z hz
  have hs : ContDiffAt ℝ ∞ (fun w : Point n => w.1.2.1) z := by fun_prop
  have hb : ContDiffAt ℝ ∞ (baseSpeed f) z :=
    (smooth hn (geometricMean_structure hn) (radial_smooth hf hp) n 1).contDiffAt
      ((rootDomain_open n).mem_nhds hz)
  have hc := (A.smooth.contDiffAt (Ioi_mem_nhds (h_pos hz))).comp z (shape_smooth hz).2.2
  exact (hs.add (hc.mul (hb.sub hs))).contDiffWithinAt

theorem polarParabolic (hn : 0 < n) (hf : Paper.Smooth f) (hp : ∀ u, 0 < f u)
    (A : Orlicz.Speed ϕ) : Parabolic (polarSpeed f ϕ) (rootDomain n) := by
  intro z hz v hv
  let V := increment v.val v.val
  have hb : 0 < fderiv ℝ (baseSpeed f) z V :=
    parabolic hn (geometricMean_structure hn) (radial_smooth hf hp) hn 1 z hz v hv
  have hd : ContDiffAt ℝ ∞ (baseSpeed f) z :=
    (smooth hn (geometricMean_structure hn) (radial_smooth hf hp) n 1).contDiffAt
      ((rootDomain_open n).mem_nhds hz)
  have ht := derivative_increment
    (((polarSmooth hn hf hp A).contDiffAt ((rootDomain_open n).mem_nhds hz)).differentiableAt
      (by simp)) V
  have hr := derivative_increment (hd.differentiableAt (by simp)) V
  have he : (fun t : ℝ => polarSpeed f ϕ (z + t • V)) =
      (fun t => z.1.2.1 + ϕ (h z) * (baseSpeed f (z + t • V) - z.1.2.1)) := by
    funext t
    unfold V
    rw [increment_data]
    rfl
  rw [he] at ht
  change 0 < fderiv ℝ (polarSpeed f ϕ) z V
  rw [ht.unique (((hr.sub_const z.1.2.1).const_mul (ϕ (h z))).const_add z.1.2.1)]
  exact mul_pos (A.pos _ (h_pos hz)) hb

private theorem combine (s c X Y Z : ℝ) (hc : 0 < c) (hab : a+b = 1)
    (hp : a*X+b*Y ≤ Z) :
    a * (s + c * (X-s)) + b * (s + c * (Y-s)) ≤ s + c * (Z-s) := by
  linear_combination mul_le_mul_of_nonneg_left hp hc.le + (s-c*s) * hab

theorem polarConcave (hn : 0 < n) (hf : Paper.Smooth f) (hp : ∀ u, 0 < f u)
    (A : Orlicz.Speed ϕ) : Analysis.Concave (polarSpeed f ϕ) (rootDomain n) := by
  have H : Analysis.Concave (baseSpeed f) (rootDomain n) :=
    concave hn (geometricMean_structure hn) (radial_smooth hf hp) hn 1
  intro y s w
  have hC := H y s w
  refine ⟨hC.1,?_⟩
  intro X hX Y hY a b ha hb hab
  let Z (D : Short.Endomorphism n) : Point n := ((y.val,s,D),w)
  have hu : 0 < ϕ (h (Z X)) := A.pos _ (h_pos (z:=Z X) hX)
  have hq := combine s _ (baseSpeed f (Z X)) (baseSpeed f (Z Y))
    (baseSpeed f (Z (a • X + b • Y))) hu hab (hC.2 hX hY ha hb hab)
  dsimp only [Z,polarSpeed,h,position] at hq ⊢
  exact hq

end Orlicz.Scalar
