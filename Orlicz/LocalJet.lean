import Orlicz.ChristoffelElementary
import Orlicz.Area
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

/-- The scalar operator of (2.3) on the open set of positive jets. -/
structure Operator (f : Profile n) (ϕ : ℝ → ℝ) (P : Point n → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ P (rootDomain n)
  elliptic : Parabolic P (rootDomain n)
  value : ∀ z ∈ rootDomain n, ∀ r, Radii z r → ‖z.1.1‖ = 1 →
    P z = Paper.radial f z.1.1 * z.1.2.1 * ϕ z.1.2.1 * pk n r - z.1.2.1

theorem radial_smooth (hf : Paper.Smooth f) (hp : ∀ u, 0 < f u) :
    PositiveSmooth (Paper.radial f) :=
  ⟨fun u => by rw [Paper.radial_val]; exact hp u,Paper.smooth_iff.mp hf⟩

theorem operator_exists (hn : 0 < n) (hf : Paper.Smooth f) (hp : ∀ u, 0 < f u)
    (A : Speed ϕ) : ∃ P, Operator f ϕ P := by
  obtain ⟨Q,E⟩ := Christoffel.speed_exists hn hn 2 (radial_smooth hf hp)
    (Christoffel.elementary hn le_rfl)
  let b (z : Point n) := z.1.2.1
  let P (z : Point n) := b z * ϕ (b z) * (Q z + b z) - b z
  have hb (z) : ContDiffAt ℝ ∞ b z := contDiffAt_fst.snd.fst
  have hc (z) (hz : z ∈ rootDomain n) : ContDiffAt ℝ ∞ ϕ (b z) :=
    A.smooth.contDiffAt (Ioi_mem_nhds hz.2.1)
  have hQ (z) (hz : z ∈ rootDomain n) := E.smooth.contDiffAt ((rootDomain_open n).mem_nhds hz)
  refine ⟨P,fun z hz => ?_,?_,?_⟩
  · exact ((((hb z).mul ((hc z hz).comp z (hb z))).mul
      ((hQ z hz).add (hb z))).sub (hb z)).contDiffWithinAt
  · intro z hz v hv
    let V : Point n := ((0,0,(innerSL ℝ v.val).smulRight v.val),0)
    have h : 0 < fderiv ℝ Q z V := E.elliptic z hz v hv
    have db : fderiv ℝ b z V = 0 := by
      erw [(hasFDerivAt_id (𝕜:=ℝ) z).fst.snd.fst.fderiv]
      rfl
    have B := ((hb z).differentiableAt (by simp)).hasFDerivAt
    have C := ((hc z hz).differentiableAt (by simp)).hasFDerivAt.comp z B
    have D := ((hQ z hz).differentiableAt (by simp)).hasFDerivAt
    have d := (((B.mul C).mul (D.add B)).sub B)
    change 0 < fderiv ℝ P z V
    erw [d.fderiv]
    change 0 < b z * ϕ (b z) * (fderiv ℝ Q z V + fderiv ℝ b z V) +
      (Q z + b z) * (b z * (fderiv ℝ ϕ (b z) (fderiv ℝ b z V)) +
        ϕ (b z) * fderiv ℝ b z V) - fderiv ℝ b z V
    simp only [db, map_zero, mul_zero, add_zero, sub_zero]
    exact mul_pos (mul_pos hz.2.1 (A.pos _ hz.2.1)) h
  · intro z hz r hr hu
    have h : normalizedSigma n r = pk n r := by
      simp only [normalizedSigma,Nat.choose_self,Nat.cast_one,div_one]
      rfl
    unfold P b
    rw [E.value z hz r hr hu,h,Real.rpow_inv_natCast_pow
      (pk_pos le_rfl hr.1).le hn.ne',sub_self,Real.rpow_zero]
    ring

end Scalar
end Orlicz
