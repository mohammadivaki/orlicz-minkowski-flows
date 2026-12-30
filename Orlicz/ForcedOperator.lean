import Orlicz.ForcedEvolution
import Orlicz.LocalSupport
import Orlicz.PrincipalSmooth

/-! # The prescribed time coefficient in the support equation

Writing h = exp(q)u with q' = 1 − η leaves a dilation term −u in
the equation for u. The last component of the shifted jet recovers q
by projection onto the unit normal. It has zero variation in every
second derivative direction.
-/

noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical ChristoffelMinkowski.Short
open ParabolicCurvature ParabolicCurvature.Analysis ParabolicCurvature.Evolution

namespace Orlicz.Forced

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 850000

attribute [local instance] derivativesGroup derivativesSpace bilinearGroup bilinearSpace
  dualGroup dualSpace derivativesFinite

variable {n : ℕ} {f : Profile n} {ϕ : ℝ → ℝ} {P : Point n → ℝ}
  {a b : ℝ} {z : Point n}

namespace Scaled

def h (z : Point n) := z.1.2.1
def w (z : Point n) := Real.exp ⟪z.1.1,z.2⟫
def height (z : Point n) := w z * h z
def density (z : Point n) := w z ^ n * radiusPolynomial n z
def factor (ϕ : ℝ → ℝ) (z : Point n) := ϕ (height z) * w z ^ n
def op (P : Point n → ℝ) (ϕ : ℝ → ℝ) (z : Point n) :=
  (P z + h z) * factor ϕ z - h z

theorem h_smooth (z : Point n) : ContDiffAt ℝ ∞ h z := contDiffAt_fst.snd.fst

theorem w_smooth (z : Point n) : ContDiffAt ℝ ∞ w z :=
  (contDiffAt_fst.fst.inner ℝ contDiffAt_snd).exp

theorem height_smooth (z : Point n) : ContDiffAt ℝ ∞ height z :=
  (w_smooth z).mul (h_smooth z)

theorem height_pos (hz : z ∈ rootDomain n) : 0 < height z :=
  mul_pos (Real.exp_pos _) hz.2.1

theorem density_smooth (hz : z ∈ rootDomain n) : ContDiffAt ℝ ∞ density z :=
  ((w_smooth z).pow n).mul (radiusPolynomial_smooth n hz)

theorem smooth (A : Orlicz.Speed ϕ) (E : Scalar.Operator f (fun _ => 1) P)
    (hz : z ∈ rootDomain n) : ContDiffAt ℝ ∞ (op P ϕ) z := by
  have hc := (A.smooth.contDiffAt (Ioi_mem_nhds (height_pos hz))).comp z (height_smooth z)
  have he := E.smooth.contDiffAt ((rootDomain_open n).mem_nhds hz)
  exact ((he.add (h_smooth z)).mul (hc.mul ((w_smooth z).pow n))).sub (h_smooth z)

theorem parabolic (A : Orlicz.Speed ϕ) (E : Scalar.Operator f (fun _ => 1) P) :
    Parabolic (op P ϕ) (rootDomain n) := by
  intro z hz v hv
  let V := rank v.val
  let c (r : ℝ) := z + r • V
  have hc : HasDerivAt c V 0 := by
    simpa only [one_smul] using! (((hasDerivAt_id' (0:ℝ)).smul_const V).const_add z)
  have hc₀ : c 0 = z := by
    unfold c
    erw [zero_smul ℝ V,add_zero]
  have hc₁ (r) : (c r).1.1 = z.1.1 := by
    change z.1.1 + r • (0 : Ambient n) = _
    rw [smul_zero,add_zero]
  have hc₂ (r) : (c r).2 = z.2 := by
    change z.2 + r • (0 : Ambient n) = _
    rw [smul_zero,add_zero]
  have hc₃ (r) : h (c r) = h z := by
    change z.1.2.1 + r • (0 : ℝ) = z.1.2.1
    rw [smul_zero,add_zero]
  have hc₄ (r) : factor ϕ (c r) = factor ϕ z := by
    simp only [factor,height,w,hc₁,hc₂,hc₃]
  have hd {F : Point n → ℝ} (hf : ContDiffAt ℝ ∞ F z) :
      HasDerivAt (fun r => F (c r)) (fderiv ℝ F z V) 0 := by
    have H : HasFDerivAt F (fderiv ℝ F z) (c 0) := by
      rw [hc₀]
      exact (hf.differentiableAt (by simp)).hasFDerivAt
    exact H.comp_hasDerivAt 0 hc
  have hu := hd (smooth A E hz)
  have hp := hd (E.smooth.contDiffAt ((rootDomain_open n).mem_nhds hz))
  have hg := ((hp.add_const (h z)).mul_const (factor ϕ z)).sub_const (h z)
  have he : fderiv ℝ (op P ϕ) z V = fderiv ℝ P z V * factor ϕ z := by
    apply hu.unique
    simpa only [op,hc₃,hc₄] using! hg
  change 0 < fderiv ℝ (op P ϕ) z V
  rw [he]
  exact mul_pos (E.elliptic z hz v hv)
    (mul_pos (A.pos _ (height_pos hz)) (pow_pos (Real.exp_pos _) n))

def domain (n : ℕ) (a b : ℝ) :=
  {z : Point n | z ∈ rootDomain n ∧ height z ∈ Ioo a b ∧ density z < b}

theorem domain_open : IsOpen (domain n a b) := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  have h₁ := (height_smooth z).continuousAt.eventually (Ioo_mem_nhds hz.2.1.1 hz.2.1.2)
  have h₂ := (density_smooth hz.1).continuousAt.eventually (gt_mem_nhds hz.2.2)
  exact Filter.inter_mem ((rootDomain_open n).mem_nhds hz.1) (Filter.inter_mem h₁ h₂)

theorem domain_initial (M : Surface n) :
    ∃ a b, 0 < a ∧ a ≤ b ∧ ∀ x : Directions n, data M.K.innerSupportFun x.val ∈ domain n a b := by
  let _ := directions_nonempty n
  obtain ⟨u,_,hu⟩ := isCompact_univ.exists_isMinOn univ_nonempty M.h.continuous.continuousOn
  obtain ⟨v,_,hv⟩ := isCompact_univ.exists_isMaxOn univ_nonempty M.h.continuous.continuousOn
  obtain ⟨y,_,hy⟩ := isCompact_univ.exists_isMaxOn univ_nonempty M.σ.continuous.continuousOn
  let b := max (M.h v) (M.σ y) + 1
  have hb : M.h v < b := (le_max_left _ _).trans_lt (lt_add_one _)
  have hc : M.σ y < b := (le_max_right _ _).trans_lt (lt_add_one _)
  have ha := half_lt_self (M.pos u)
  refine ⟨M.h u / 2,b,half_pos (M.pos u),ha.le.trans ((hu (mem_univ v)).trans hb.le),?_⟩
  intro x
  have hw : w (data M.K.innerSupportFun x.val) = 1 := by
    have ht : ⟪x.val,(data M.K.innerSupportFun x.val).2⟫ = 0 :=
      Newton.project_normal (unit_norm x) _
    change Real.exp ⟪x.val,(data M.K.innerSupportFun x.val).2⟫ = 1
    rw [ht,Real.exp_zero]
  refine ⟨(Scalar.initial M).2 x,?_,?_⟩
  · rw [height,hw,one_mul]
    exact ⟨ha.trans_le (hu (mem_univ x)),(hv (mem_univ x)).trans_lt hb⟩
  rw [density,hw,one_pow,one_mul,Path.radius_polynomial,M.density]
  exact (hy (mem_univ x)).trans_lt hc

theorem polynomial {r : Fin n → ℝ} (hr : Radii z r) : radiusPolynomial n z = pk n r := by
  obtain ⟨_,e,he,hd⟩ := hr
  have hu : unitNormal z = z.1.1 := by rw [unitNormal,he.unit,inv_one,one_smul]
  apply radiusPolynomial_diagonal (z:=z) (e:=e) (hu.symm ▸ he)
  ext i j
  have hd' (a b : Fin n) : ⟪e a,z.1.2.2 (e b)⟫ = Newton.diag r a b :=
    congrFun (congrFun hd a) b
  by_cases hij : i = j
  · subst j
    simp [compression,hd',Newton.diag]
  simp [compression,hd',Newton.diag,hij,Ne.symm hij]

theorem state_shift (z : Point n) (q : ℝ) : (shift z q).1 = z.1 := by
  change z.1 + q • (0 : State n) = _
  have hv : q • (0 : State n) = 0 := smul_zero (A:=State n) q
  rw [hv,add_zero]

theorem weight_shift (hx : ‖z.1.1‖ = 1) (ho : ⟪z.1.1,z.2⟫ = 0) (q : ℝ) :
    w (shift z q) = Real.exp q := by
  rw [w,state_shift]
  change Real.exp ⟪z.1.1,z.2 + q • z.1.1⟫ = _
  rw [inner_add_right,real_inner_smul_right,ho,real_inner_self_eq_norm_sq,hx,one_pow,mul_one,zero_add]

end Scaled

open Scaled in
theorem operator_exists (hn : 0 < n) (hf : Paper.Smooth f) (hp : ∀ u, 0 < f u)
    (A : Orlicz.Speed ϕ) (M : Surface n) :
    ∃ (G : Point n → ℝ) (U : Set (Point n)) (a b : ℝ), 0 < a ∧ a ≤ b ∧
      IsOpen U ∧ ContDiffOn ℝ ∞ G U ∧
      (∀ x : Directions n, data M.K.innerSupportFun x.val ∈ U) ∧
      Elliptic (ParabolicCurvature.Analysis.rate G M.K.innerSupportFun) ∧
      ∀ z : Point n, ‖z.1.1‖ = 1 → ⟪z.1.1,z.2⟫ = 0 → ∀ q : ℝ, shift z q ∈ U →
        z ∈ rootDomain n ∧ Real.exp q * z.1.2.1 ∈ Icc a b ∧
        ∀ r, Radii z r → Real.exp q ^ n * pk n r ≤ b ∧
          G (shift z q) = Paper.radial f z.1.1 * z.1.2.1 * ϕ (Real.exp q * z.1.2.1) *
            (Real.exp q ^ n * pk n r) - z.1.2.1 := by
  have A₁ : Orlicz.Speed (fun _ => 1) := ⟨contDiffOn_const,fun _ _ => one_pos⟩
  obtain ⟨P,E⟩ := Scalar.operator_exists hn hf hp A₁
  obtain ⟨a,b,ha,hb,hM⟩ := domain_initial M
  refine ⟨op P ϕ,domain n a b,a,b,ha,hb,domain_open,
    fun z hz => (Scaled.smooth A E hz.1).contDiffWithinAt,hM,?_,?_⟩
  · exact fun x v hv => parabolic A E _ (Scalar.initial M |>.2 x) v hv
  intro z hx ho q hz
  have hD := hz.1
  have hz' : z ∈ rootDomain n := by
    simpa only [rootDomain,mem_ofPred_eq,StrictJet,state_shift] using hD
  have hw := weight_shift hx ho q
  refine ⟨hz',?_,fun r hr => ?_⟩
  · have hh := hz.2.1
    rw [height,h,hw,state_shift] at hh
    exact Ioo_subset_Icc_self hh
  have hr' : Radii (shift z q) r := by
    simpa only [Radii,state_shift] using hr
  have hu : ‖(shift z q).1.1‖ = 1 := by rw [state_shift,hx]
  have hs := hz.2.2
  rw [Scaled.density,hw,polynomial hr'] at hs
  refine ⟨hs.le,?_⟩
  rw [op,E.value _ hD _ hr' hu,Scaled.factor,height,h,hw,state_shift]
  ring

end Orlicz.Forced
