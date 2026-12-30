import Orlicz.CounterUnit
import Orlicz.CounterTimeUnique

/-! # Decay on the orthogonal complement at the reference translate -/

noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff NNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical ChristoffelMinkowski.Short
open TauCeti TauCeti.ParabolicSpaceTime
open ParabolicCurvature.Analysis


namespace Orlicz.Counter.Time

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 750000

attribute [local instance] derivativesGroup derivativesSpace bilinearGroup bilinearSpace
  dualGroup dualSpace derivativesFinite

open ParabolicCurvature ParabolicCurvature.Evolution

namespace Spectrum

variable {α : ℝ≥0} {D : Ambient 2 → Rate 2} {T : ℝ}
  {W : Solver 2 α T} {B : Rates 2 α T} {a : Jets 2 α T} {u : ℝ → Ambient 2 → ℝ}

variable {G : Point 2 → ℝ}

structure Stable (v : S → ℝ) : Prop where
  mean : ∫ x, v x ∂area 2 = 0
  trans : ∀ b : Ambient 2, ∫ x, weight 0 0 x * v x * ⟪b,x.val⟫ ∂area 2 = 0

def Ref (G : Point 2 → ℝ) := rate G (base 0 0)

theorem moment_preserved (hT : 0 < T) (A : Scalar.Operator (f 0) (fun _ => 1) G)
    (h : solves (Ref G) a u) {v : Ambient 2 → ℝ}
    (hv : Newton.Smooth v) {l : ℝ} (hl : ∀ x : S, L G (base 0 0) v x = l*v x.val)
    (hm : ∫ x, weight 0 0 x * v x.val * u 0 x.val ∂area 2 = 0) (t : Icc (0:ℝ) T) :
    ∫ x, weight 0 0 x * v x.val * u t x.val ∂area 2 = 0 := by
  let m (s : ℝ) := ∫ x, weight 0 0 x * v x.val * u s x.val ∂area 2
  have hd (s : Icc (0:ℝ) T) : HasDerivWithinAt m (l*m s) (Icc 0 T) s := by
    have hh := moment_deriv small_zero x_zero A (v:=v) (fun x => (hv x).of_le (by simp))
      (y:=0) hl (fun t => (h t).1) (F:=fun _ => 0) continuous_const
      (fun r x => by rw [add_zero]; exact (h r).2 x) s
    simp only [mul_zero,integral_zero,add_zero] at hh
    exact hh
  exact (scalar_exp hT hd t).trans ((congrArg (_ * ·) hm).trans (mul_zero _))

theorem stable_preserved (hT : 0 < T) (A : Scalar.Operator (f 0) (fun _ => 1) G)
    (h : solves (Ref G) a u) (hs : Stable fun x => u 0 x.val) (t : Icc (0:ℝ) T) :
    Stable fun x => u t x.val := by
  constructor
  · have he (x : S) : weight 0 0 x * base 0 0 x.val = 1 := by
      rw [ref_weight,show base 0 0 x.val = Hp 0 0 0 x from rfl,one_div,
        inv_mul_cancel₀ (Hp_pos small_zero x_zero 0 x).ne']
    have hv (x : S) : L G (base 0 0) (base 0 0) x = 2 * base 0 0 x.val :=
      growing small_zero x_zero A 0 x
    have hh := moment_preserved hT A h (base_smooth 0 0) hv
      (by simp_rw [he,one_mul]; exact hs.mean) t
    simpa only [he,one_mul] using hh
  intro b
  have hv (x : S) : L G (base 0 0) (fun z => ⟪b,z⟫) x = 0 * ⟪b,x.val⟫ :=
    (translation small_zero x_zero A 0 b x).trans (zero_mul _).symm
  have he (r : ℝ) (x : S) : weight 0 0 x * ⟪b,x.val⟫ * u r x.val =
      weight 0 0 x * u r x.val * ⟪b,x.val⟫ := mul_right_comm _ _ _
  have hh := moment_preserved hT A h (v:=fun z => ⟪b,z⟫)
    (fun _ => contDiffAt_const.inner ℝ contDiffAt_id) hv
    (by simp_rw [he]; exact hs.trans _) t
  simpa only [he] using hh

theorem scalar_decay {E d : ℝ → ℝ} (hd : ∀ t : Icc (0:ℝ) T,
    HasDerivWithinAt E (d t) (Icc 0 T) t) (hi : ∀ t : Icc (0:ℝ) T, d t ≤ -4*E t)
    (t : Icc (0:ℝ) T) : Real.exp (4*t.val) * E t ≤ E 0 := by
  let f (s : ℝ) := Real.exp (4*s) * E s
  let g (s : ℝ) := Real.exp (4*s) * (d s + 4*E s)
  have hh (s) (hs : s ∈ Icc 0 T) : HasDerivWithinAt f (g s) (Icc 0 T) s := by
    refine ((((hasDerivAt_id' s).const_mul 4).exp.hasDerivWithinAt).mul
      (hd ⟨s,hs⟩)).congr_deriv ?_
    unfold g
    ring
  have hf : AntitoneOn f (Icc 0 T) := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
    (fun s hs => (hh s hs).continuousWithinAt)
    (f':=g) (fun s hs => (hh s (interior_subset hs)).mono interior_subset) fun s hs =>
      mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by
        have h : d s ≤ -4*E s := hi ⟨s,interior_subset hs⟩
        linarith)
  simpa [f] using hf (left_mem_Icc.mpr (t.prop.1.trans t.prop.2)) t.prop t.prop.1

theorem energy_decay (hT : 0 < T) (A : Scalar.Operator (f 0) (fun _ => 1) G)
    (h : solves (Ref G) a u) (hs : Stable fun x => u 0 x.val) (t : Icc (0:ℝ) T) :
    Real.exp (4*t.val) * energyOf (fun x => u t x.val) ≤ energyOf (fun x => u 0 x.val) := by
  let d (s : ℝ) := 2 * ∫ x, weight 0 0 x * u s x.val * L G (base 0 0) (u s) x ∂area 2
  refine scalar_decay (E:=fun z => energyOf fun x => u z x.val) (d:=d)
    (fun s => energy_deriv (rate_smooth small_zero x_zero A 0) refWeight.continuous
      (fun z => (h z).1) (fun z => (h z).2) s) ?_ t
  intro s
  have hh := stable_preserved hT A h hs s
  have hi := energy A (h s).1.1 hh.mean hh.trans
  have he (x : S) : weight 0 0 x * L G (base 0 0) (u s) x * u s x.val =
      weight 0 0 x * u s x.val * L G (base 0 0) (u s) x := mul_right_comm _ _ _
  simp_rw [he,mul_assoc (weight 0 0 _) (u s _),← sq] at hi
  unfold d energyOf
  simp_rw [mul_assoc (weight 0 0 _) (u s _)]
  linarith

def initialConstant : ℝ := 2 * (area 2).real univ

theorem initialBound {w : Ambient 2 → ℝ} {b : Space 2 α} (hb : Represents b w) :
    energyOf (fun x => w x.val) ≤ initialConstant * ‖b‖ ^ 2 := by
  have hh (x : S) : |w x.val| ≤ ‖b‖ := by
    have hu := b.norm_apply_le x
    rw [hb.2] at hu
    exact (norm_fst_le (delta w x.val).1.2).trans
      ((norm_snd_le _).trans ((norm_fst_le _).trans hu))
  have hi : Integrable (fun x : S => weight 0 0 x * w x.val ^ 2) (area 2) :=
    integrable_cont _ (refWeight.continuous.mul ((continuous_slice hb.1).pow 2))
  have hv : ∀ x : S, weight 0 0 x * w x.val ^ 2 ≤ 2 * ‖b‖ ^ 2 := by
    intro x
    have he := pow_le_pow_left₀ (abs_nonneg _) (hh x) 2
    rw [sq_abs] at he
    exact mul_le_mul (weight_bounds x).2 he (sq_nonneg _) (by norm_num)
  refine (integral_mono hi (integrable_const _) hv).trans_eq ?_
  rw [integral_const,smul_eq_mul,initialConstant]
  ring

end Spectrum
end Orlicz.Counter.Time
