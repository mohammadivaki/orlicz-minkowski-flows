import Orlicz.CounterCapsKernel

/-! # The cap identity and its diagonal determinant -/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace Orlicz.Counter

set_option maxHeartbeats 600000
set_option synthInstance.maxSize 1024

variable {ε : ℝ} {K : CapKernel}

theorem representation (hε : Small ε) :
    ∃ m n : Weight, ContDiff ℝ ∞ m ∧ ContDiff ℝ ∞ n ∧ Represents ε (row m n) ∧
      ∀ᶠ p in 𝓝 (0 : Param), row m n (p.1,p.2,0) = diagonal ε p := by
  obtain ⟨C⟩ := chart_exists ε
  obtain ⟨j,hj,he⟩ := C.global_jac
  let G := Newton.ambientDensity 2 (Hext ε)
  let m := fun q => j q * G (C.ψ q)
  let n := fun q => j q * G (-C.ψ q)
  have hm : ContDiff ℝ ∞ m := hj.mul ((gext_smooth ε).comp C.smooth)
  have hn : ContDiff ℝ ∞ n := hj.mul ((gext_smooth ε).comp C.smooth.neg)
  refine ⟨m,n,hm,hn,?_,?_⟩
  · have h₀ := C.entry_representation (b := G) hε hm
      (he.mono fun q h => congrArg (· * G (C.ψ q)) h)
    have h₁ := C.entry_representation (b := fun z => G (-z)) hε hn
      (he.mono fun q h => congrArg (· * G (-C.ψ q)) h)
    unfold Represents
    filter_upwards [h₀,h₁] with p hp hq hx F hF hz
    rw [W_caps ε p hF,row_integral hm.continuous hn.continuous p hF]
    refine congrArg₂ (·+·) ?_ ?_
    · have h := hp hx (fun s => F s 0) ((continuous_apply _).comp hF)
        (fun s hs => congrFun (hz s hs) 0)
      simpa only [G,Newton.ambientDensity_dir] using! h
    · have h := hq hx (fun s => F s 1) ((continuous_apply _).comp hF)
        (fun s hs => congrFun (hz s hs) 1)
      have hd (u : Directions 2) : G (-u.val) = g ε (opposite u) :=
        Newton.ambientDensity_dir 2 (Hext ε) (opposite u)
      simpa only [hd] using h
  · have ht : Tendsto (fun p : Param => (p,(0:Plane))) (𝓝 0) (𝓝 0) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    filter_upwards [ht.eventually he,C.center_eq,C.jac_zero] with p hp ha hb
    let u : Directions 2 := ⟨e p.2,mem_sphere_zero_iff_norm.mpr (norm_e _)⟩
    have hu : u.val 2 = 0 := by simp [u,e]
    have h₀ : G (e p.2) = 1+2*ε*Real.sin p.2 :=
      (Newton.ambientDensity_dir 2 (Hext ε) u).trans (g_equator ε u hu)
    have h₁ : G (-e p.2) = 1-2*ε*Real.sin p.2 := by
      exact (Newton.ambientDensity_dir 2 (Hext ε) (opposite u)).trans
        ((g_equator ε (opposite u) (by simp [opposite,hu])).trans (by
          simp [u,opposite,e,sub_eq_add_neg]))
    have h : j (p,0) = 1 / Real.sqrt (factor ε p) := hp.trans hb
    simp only [row,entry_diag,m,n,h,ha,h₀,h₁,diagonal]
    ext i
    fin_cases i <;> simp <;> ring

def capDet (K : CapKernel) (p : Param) :=
  K (p.1,p.2,0) 0 * deriv (fun y => K (p.1,y,0) 1) p.2 -
  K (p.1,p.2,0) 1 * deriv (fun y => K (p.1,y,0) 0) p.2

theorem determinant_formula
    (hd : ∀ᶠ p in 𝓝 (0 : Param), K (p.1,p.2,0) = diagonal ε p) :
    ∀ᶠ p in 𝓝 (0 : Param), capDet K p =
      -4*ε*(2*Real.pi/Real.sqrt (factor ε p))^2*Real.cos p.2 := by
  filter_upwards [eventually_eventually_nhds.mpr hd,scales_pos ε] with p hp hs
  let A := fun y => 2*Real.pi/Real.sqrt (factor ε (p.1,y))
  let B := fun y => 2*ε*Real.sin y
  have ht : Tendsto (fun y => (p.1,y)) (𝓝 p.2) (𝓝 p) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have h₀ : (fun y => K (p.1,y,0) 0) =ᶠ[𝓝 p.2] fun y => A y * (1+B y) := by
    filter_upwards [ht.eventually hp] with y hy
    rw [hy]
    simp [diagonal,A,B]
    ring
  have h₁ : (fun y => K (p.1,y,0) 1) =ᶠ[𝓝 p.2] fun y => A y * (1-B y) := by
    filter_upwards [ht.eventually hp] with y hy
    rw [hy]
    simp [diagonal,A,B]
    ring
  have hf : 0 < factor ε p := mul_pos hs.1 hs.2
  have hg : DifferentiableAt ℝ (fun y => factor ε (p.1,y)) p.2 := by
    unfold factor
    fun_prop
  have hA : DifferentiableAt ℝ A p.2 :=
    (differentiableAt_const _).div (hg.sqrt hf.ne') (Real.sqrt_pos.mpr hf).ne'
  have hB : HasDerivAt B (2*ε*Real.cos p.2) p.2 :=
    (Real.hasDerivAt_sin _).const_mul _
  have hu := hA.hasDerivAt.mul (hB.const_add 1)
  have hl := hA.hasDerivAt.mul (hB.const_sub 1)
  unfold capDet
  have e₀ : K (p.1,p.2,0) 0 = A p.2 * (1+B p.2) := h₀.self_of_nhds
  have e₁ : K (p.1,p.2,0) 1 = A p.2 * (1-B p.2) := h₁.self_of_nhds
  rw [e₀,e₁,(hu.congr_of_eventuallyEq h₀).deriv,
    (hl.congr_of_eventuallyEq h₁).deriv]
  change A p.2 * (1+B p.2) * _ - A p.2 * (1-B p.2) * _ = -4*ε*(A p.2)^2*Real.cos p.2
  ring

theorem determinant_ne (hε : 0 < ε)
    (hd : ∀ᶠ p in 𝓝 (0 : Param), K (p.1,p.2,0) = diagonal ε p) :
    ∀ᶠ p in 𝓝 (0 : Param), capDet K p ≠ 0 := by
  have hc : Continuous (fun p : Param => Real.cos p.2) := by fun_prop
  filter_upwards [determinant_formula hd,scales_pos ε,(hc.tendsto 0).eventually
    (lt_mem_nhds (show (0:ℝ) < Real.cos (0:Param).2 by simp))] with p hp hs ht
  have hf : 0 < factor ε p := mul_pos hs.1 hs.2
  rw [hp]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hε.ne') (by positivity)) ht.ne'

end Orlicz.Counter
