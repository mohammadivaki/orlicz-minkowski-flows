import Orlicz.CounterCapsCoordinates

/-! # Area Jacobian at the two poles of the perturbed caps -/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace Orlicz.Counter

set_option maxHeartbeats 600000
set_option synthInstance.maxSize 1024

def transverse (y : ℝ) : Ambient 2 := !₂[-Real.sin y,Real.cos y,0]
def vertical : Ambient 2 := !₂[0,0,1]

theorem basisPoint_sum (y c a b : ℝ) :
    basisPoint y c a b = c • e y + a • transverse y + b • vertical := by
  ext i
  fin_cases i <;> simp [basisPoint,e,transverse,vertical] <;> ring

namespace Chart

variable {ε : ℝ} (C : Chart ε)
def D (p : Param) (z : Plane) := fderiv ℝ (fun w => C.ψ (p,w)) z
def jac (q : Param × Plane) : ℝ := (C.D q.1 q.2).normDet

theorem D_smooth : ContDiff ℝ ∞ (fun q : Param × Plane => C.D q.1 q.2) := by
  let G := fun (q : Param × Plane) w => C.ψ (q.1,w)
  have hc : ContDiff ℝ ∞ G.uncurry :=
    C.smooth.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
  exact ContDiff.fderiv (f := G) (g := Prod.snd) hc contDiff_snd (by simp)

theorem slice_smooth (p : Param) : ContDiff ℝ ∞ (fun w => C.ψ (p,w)) :=
  C.smooth.comp (contDiff_const.prodMk contDiff_id)

theorem D_zero : ∀ᶠ p in 𝓝 (0 : Param), ∀ v : Plane,
    C.D p 0 v = (v 0 / Real.sqrt (R+p.1)) • transverse p.2 +
      (v 1 / Real.sqrt (R+p.1-2*ε*Real.sin p.2)) • vertical := by
  have ht : Tendsto (fun p : Param => (p,e p.2)) (𝓝 0) (𝓝 (0,e 0)) :=
    (continuous_id.prodMk (e_smooth.continuous.comp continuous_snd)).tendsto _
  have hx : Tendsto (fun p : Param => (p,(0:Plane))) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [ht.eventually ((scales_smooth ε).1.eventually (by simp)),
    ht.eventually ((scales_smooth ε).2.eventually (by simp)),
    ht.eventually (good_near ε),C.center_eq,hx.eventually (eventually_eventually_nhds.mpr C.fixed)] with p ha hb hg he hf
  let u := fun z : Plane => C.ψ (p,z)
  have h₀ : u 0 = e p.2 := he
  have hc : ContDiffAt ℝ ∞ (fun z => (p,u z)) 0 :=
    contDiffAt_const.prodMk (C.slice_smooth p).contDiffAt
  have hA := (ha.of_le (show (∞ : ℕ∞ω) ≤ ω from le_top))
  have hB := (hb.of_le (show (∞ : ℕ∞ω) ≤ ω from le_top))
  change ContDiffAt ℝ ∞ _ (p,e p.2) at hA hB
  change Good ε p (e p.2) at hg
  rw [← h₀] at hA hB hg
  let A := fun z => (Real.sqrt (eqScale p (u z)))⁻¹
  let B := fun z => (Real.sqrt (latScale ε p (u z)))⁻¹
  have hdA : DifferentiableAt ℝ A 0 :=
    ((hA.comp 0 hc).differentiableAt (by simp)).inv (Real.sqrt_pos.mpr hg.2.1).ne'
  have hdB : DifferentiableAt ℝ B 0 :=
    ((hB.comp 0 hc).differentiableAt (by simp)).inv (Real.sqrt_pos.mpr hg.2.2).ne'
  let a := fun z : Plane => z 0 * A z
  let b := fun z : Plane => z 1 * B z
  let c := fun z : Plane => Real.sqrt (1-a z^2-b z^2)
  have hda := (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (0 : Plane) 0).mul hdA.hasFDerivAt
  have hdb := (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (0 : Plane) 1).mul hdB.hasFDerivAt
  change HasFDerivAt a _ 0 at hda
  change HasFDerivAt b _ 0 at hdb
  have hdc : HasFDerivAt (𝕜 := ℝ) c 0 0 := by
    have hh := (((hasFDerivAt_const (𝕜 := ℝ) (1:ℝ) (0:Plane)).sub
      (hda.pow 2)).sub (hdb.pow 2)).sqrt (by simp [a,b])
    simpa [a,b] using! hh
  have hfix : u =ᶠ[𝓝 0] fun z => c z • e p.2 + a z • transverse p.2 + b z • vertical := by
    filter_upwards [((continuous_const (y := p)).prodMk continuous_id).continuousAt
      (x := (0 : Plane)) |>.eventually hf] with z hz
    exact hz.trans (by simp only [back,basisPoint_sum,a,b,c,A,B,u,div_eq_mul_inv]; rfl)
  have hh := ((hdc.smul_const (e p.2)).add (hda.smul_const (transverse p.2))).add
    (hdb.smul_const vertical)
  intro v
  change fderiv ℝ u 0 v = _
  rw [(hh.congr_of_eventuallyEq hfix).fderiv]
  simp [A,B,h₀,eqScale_e,latScale_e,div_eq_mul_inv,mul_comm]

end Chart

end Orlicz.Counter
