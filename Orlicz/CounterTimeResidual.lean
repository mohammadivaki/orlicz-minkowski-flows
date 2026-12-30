import Orlicz.CounterTimeScalar
import Orlicz.CounterTimeCylinder

/-! # The right hand side and its derivative at a translate -/

noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff NNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical ChristoffelMinkowski.Short
open TauCeti TauCeti.ParabolicSpaceTime
open ParabolicCurvature.Analysis

namespace Orlicz.Counter.Time

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000

attribute [local instance] derivativesGroup derivativesSpace bilinearGroup bilinearSpace
  dualGroup dualSpace derivativesFinite

variable {α : ℝ≥0} {T : ℝ} {n : ℕ}

open MeasureTheory ParabolicCurvature ParabolicCurvature.Evolution

def height : Point 2 →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (Ambient 2 →L[ℝ] Ambient 2)).comp
    ((ContinuousLinearMap.snd ℝ (Ambient 2) (ℝ × (Ambient 2 →L[ℝ] Ambient 2))).comp
      (ContinuousLinearMap.fst ℝ (Short.State 2) (Ambient 2)))

theorem height_apply (z : Point 2) : height z = z.1.2.1 := rfl

theorem norm_height : ‖height‖ ≤ 1 := by
  apply height.opNorm_le_bound zero_le_one
  intro z
  rw [height_apply,one_mul,Prod.norm_def,Prod.norm_def,Prod.norm_def]
  exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))

def actual (G : Point 2 → ℝ) (ϕ : ℝ → ℝ) (z : Point 2) :=
  (G z + height z) * ϕ (height z) - height z

variable {ε x y : ℝ} {G : Point 2 → ℝ} {ϕ : ℝ → ℝ}

theorem actual_rate (A : Scalar.Operator (f ε) (fun _ => 1) G)
    (hϕ : Speed ϕ) (z : Point 2) (hz : z ∈ rootDomain 2) (v : Point 2) :
    fderiv ℝ (actual G ϕ) z v =
      (G z + height z) * (deriv ϕ (height z) * height v) +
      ϕ (height z) * (fderiv ℝ G z v + height v) - height v := by
  have hc := (A.smooth.contDiffAt ((rootDomain_open 2).mem_nhds hz)).differentiableAt
    (by simp)
  have he := (hϕ.smooth.contDiffAt (Ioi_mem_nhds (show 0 < height z from hz.2.1))).differentiableAt
    (by simp)
  have hd := ((hc.hasFDerivAt.add (height.hasFDerivAt (x:=z))).mul
    (he.hasFDerivAt.comp z height.hasFDerivAt)).sub height.hasFDerivAt
  have hv : fderiv ℝ ϕ (height z) (height v) = deriv ϕ (height z) * height v := by
    rw [mul_comm,← smul_eq_mul,deriv,← map_smul,smul_eq_mul,mul_one]
  erw [hd.fderiv]
  change (G z + height z) * fderiv ℝ ϕ (height z) (height v) +
      ϕ (height z) * (fderiv ℝ G z v + height v) - height v = _
  rw [hv]

theorem actual_operator (A : Scalar.Operator (f ε) (fun _ => 1) G)
    (hϕ : Speed ϕ) : Scalar.Operator (f ε) ϕ (actual G ϕ) := by
  refine ⟨?_,?_,?_⟩
  · intro z hz
    have hc := hϕ.smooth.contDiffAt (Ioi_mem_nhds (show 0 < height z from hz.2.1))
    exact (((A.smooth z hz).add height.contDiff.contDiffWithinAt).mul
      ((hc.comp z height.contDiff.contDiffAt).contDiffWithinAt)).sub
        height.contDiff.contDiffWithinAt
  · intro z hz v hv
    rw [actual_rate A hϕ z hz]
    simp only [height_apply, mul_zero,add_zero,zero_add,sub_zero]
    exact mul_pos (hϕ.pos _ hz.2.1) (A.elliptic z hz v hv)
  · intro z hz r hr hu
    rw [actual,A.value z hz r hr hu,height_apply]
    ring

def Ht : Jets 2 α T →L[ℝ] Round 2 α T := HolderSpace.compLeftL height
theorem Ht_apply (u : Jets 2 α T) (q : Cyl (Directions 2) T) : Ht u q = height (u q) := rfl
theorem Ht_bound (u : Jets 2 α T) : ‖Ht u‖ ≤ ‖u‖ :=
  ((Ht.le_of_opNorm_le ((HolderSpace.norm_compLeftL_le height).trans norm_height) u).trans_eq
    (one_mul _))

def mul : Round 2 α T →L[ℝ] Round 2 α T →L[ℝ] Round 2 α T :=
  (ContinuousLinearMap.lsmul ℝ ℝ).compHolder₂

theorem mul_apply (a b : Round 2 α T) (q) : mul a b q = a q * b q := by
  rw [mul,ContinuousLinearMap.compHolder₂_apply]
  rfl

theorem norm_mul (a b : Round 2 α T) : ‖mul a b‖ ≤ ‖a‖ * ‖b‖ := by
  refine ((ContinuousLinearMap.lsmul ℝ ℝ).norm_compHolder₂_apply_le a b).trans ?_
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact (mul_le_mul_of_nonneg_right ContinuousLinearMap.opNorm_lsmul_le
    (norm_nonneg a)).trans_eq (one_mul _)

def sourceK (M : ℝ) := M * (2+4*M)
def slopeK (M : ℝ) := M * (4+20*M) + (2+4*M) * (M+1)

variable {Z : Jets 2 α T} {B : Rates 2 α T} {F : ℝ → Pair} {r d M : ℝ}
    {P : Jets 2 α T → Round 2 α T}

structure Evaluation (ε x y : ℝ) (G : Point 2 → ℝ) (F : ℝ → Pair)
    (Z : Jets 2 α T) (B : Rates 2 α T) (P : Jets 2 α T → Round 2 α T) : Prop where
  value : ∀ q, Z q = data (base ε (x,y)) q.val.space.val
  applied : Acts (rate G (base ε (x,y))) B
  function : ∀ q, P Z q = actual G (Counter.speed F) (Z q)
  derivative : ∀ b q, fderiv ℝ P Z b q = fderiv ℝ (actual G (Counter.speed F)) (Z q) (b q)

namespace Evaluation

variable (J : Evaluation ε x y G F Z B P)

include J

theorem height_eq (q) : Ht Z q = Hp ε x y q.val.space := by
  rw [Ht_apply,J.value]
  rfl

theorem rhs (hε : Small ε) (hx : x ∈ Ico 0 R) (A : Scalar.Operator (f ε) (fun _ => 1) G)
    (hF : Perturbation F) (q) : P Z q =
      Hp ε x y q.val.space * (Counter.speed F (Hp ε x y q.val.space) - 1) := by
  rw [J.function,J.value,base_speed hε (Ico_subset_Icc_self hx)
    (actual_operator A (speed_smooth hF))]

theorem difference (hε : Small ε) (hx : x ∈ Ico 0 R) (A : Scalar.Operator (f ε) (fun _ => 1) G)
    (hF : Perturbation F) {U V : Round 2 α T}
    (hu : ∀ p, U p = χ F (Ht Z p)) (hv : ∀ p, V p = deriv (Counter.speed F) (Ht Z p))
    (b : Jets 2 α T) :
    (fderiv ℝ P Z - B) b = mul (Ht Z) (mul V (Ht b)) + mul U (B b + Ht b) := by
  apply HolderSpace.ext
  intro p
  have hi : Z p ∈ rootDomain 2 := by rw [J.value]; exact base_inside hε (Ico_subset_Icc_self hx) _ _
  have he : G (Z p) = 0 := by
    rw [J.value,base_speed hε (Ico_subset_Icc_self hx) A,sub_self,mul_zero]
  have hb : B b p = fderiv ℝ G (Z p) (b p) := by rw [J.applied,J.value]; rfl
  change (fderiv ℝ P Z b - B b) p = _
  rw [HolderSpace.sub_apply,HolderSpace.add_apply,mul_apply,
    mul_apply,mul_apply,HolderSpace.add_apply,hb,J.derivative,actual_rate A (speed_smooth hF) _ hi,
    hu,hv,χ,Ht_apply,Ht_apply,he]
  ring

theorem estimate (hε : Small ε) (hx : x ∈ Ico 0 R) (A : Scalar.Operator (f ε) (fun _ => 1) G)
    (hF : Perturbation F) (hα : 0 < α) (S : Scale F x d) (hz : ‖Z‖ ≤ M) (hb : ‖B‖ ≤ M) :
    ‖P Z‖ ≤ sourceK M * d ∧ ‖fderiv ℝ P Z - B‖ ≤ slopeK M * d := by
  have hh (p) : Ht Z p ∈ band x := by rw [J.height_eq]; exact Hp_bounds hε hx.1 _ _
  obtain ⟨U,V,hu,hv,hu',hv'⟩ := S.holder hF hx.2 hα hh
  have h₀ := (Ht_bound Z).trans hz
  have hM := (norm_nonneg Z).trans hz
  have hd := S.positive
  have he : ‖U‖ ≤ (2+4*M)*d := hu'.trans (by gcongr)
  have he' : ‖V‖ ≤ (4+20*M)*d := hv'.trans (by gcongr)
  constructor
  · have eq : P Z = mul (Ht Z) U := by
      apply HolderSpace.ext
      intro p
      rw [J.rhs hε hx A hF,mul_apply,hu,J.height_eq]
      rfl
    rw [eq]
    exact (norm_mul _ _).trans ((mul_le_mul h₀ he (norm_nonneg _) hM).trans_eq
      (by unfold sourceK; ring))
  · apply ContinuousLinearMap.opNorm_le_bound _ (by unfold slopeK; positivity)
    intro b
    rw [J.difference hε hx A hF hu hv]
    have hb' : ‖B b + Ht b‖ ≤ (M+1)*‖b‖ :=
      (norm_add_le _ _).trans ((add_le_add (B.le_of_opNorm_le hb b) (Ht_bound b)).trans_eq
        (by ring))
    exact (norm_add_le _ _).trans ((add_le_add ((norm_mul _ _).trans (mul_le_mul h₀
      ((norm_mul _ _).trans (mul_le_mul he' (Ht_bound b) (norm_nonneg _) (by positivity)))
      (norm_nonneg _) hM)) ((norm_mul _ _).trans (mul_le_mul he hb' (norm_nonneg _) (by positivity)))).trans_eq (by unfold slopeK; ring))

end Evaluation
end Orlicz.Counter.Time
