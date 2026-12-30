import Orlicz.CounterTimeSymmetry
import Orlicz.ApproxVariation

/-! # Evolution of the weighted moments and of the energy -/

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

open MeasureTheory

theorem differentiate {S : Type} [MetricSpace S] [MeasurableSpace S]
    [BorelSpace S] [CompactSpace S] {μ : Measure S} [IsFiniteMeasure μ]
    {F G : ℝ → S → ℝ} (hF : ∀ t ∈ Icc 0 T, Continuous (F t))
    (hG : Continuous (fun p : Icc (0:ℝ) T × S => G p.1 p.2))
    (hd : ∀ t ∈ Icc 0 T, ∀ u : S, HasDerivWithinAt
      (fun r => F r u) (G t u) (Icc 0 T) t) (t : Icc (0:ℝ) T) :
    HasDerivWithinAt (fun r => ∫ u, F r u ∂μ) (∫ u, G t u ∂μ) (Icc 0 T) t := by
  classical
  let f (z : ℝ) : C(S,ℝ) := if hz : z ∈ Icc 0 T then ⟨_,hF z hz⟩ else 0
  have hc : ∀ z ∈ Icc 0 T, Continuous (G z) := fun z hz =>
    hG.comp ((continuous_const (y := (⟨z,hz⟩ : Icc (0:ℝ) T))).prodMk continuous_id)
  let g (z : ℝ) : C(S,ℝ) := if hz : z ∈ Icc 0 T then ⟨_,hc z hz⟩ else 0
  have hf (z : ℝ) (hz : z ∈ Icc 0 T) : ⇑(f z) = F z := by simp only [f,dite_eq_left hz,ContinuousMap.coe_mk]
  have hg (z : ℝ) (hz : z ∈ Icc 0 T) : ⇑(g z) = G z := by simp only [g,dite_eq_left hz,ContinuousMap.coe_mk]
  have hcg : Continuous (fun z : Icc (0:ℝ) T => g z) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact hG.congr fun p => congrFun (hg p.1 p.1.prop).symm p.2
  have he (z : ℝ) (hz : z ∈ Icc 0 T) (u : S) :
      HasDerivWithinAt (fun r => f r u) (g z u) (Icc 0 T) z := by
    rw [hg _ hz]
    exact (hd z hz u).congr (fun r hr => congrFun (hf r hr) u) (congrFun (hf _ hz) u)
  have hh := derivative_of_pointwise (convex_Icc 0 T) f g hcg he _ t.prop
  have hi := (integrate μ).hasFDerivAt.comp_hasDerivWithinAt t.val hh
  change HasDerivWithinAt (fun z => ∫ u, f z u ∂μ) (∫ u, g t u ∂μ) (Icc 0 T) t at hi
  rw [hg _ t.prop] at hi
  exact hi.congr (fun r hr => by rw [hf _ hr]) (by rw [hf _ t.prop])

variable {u : ℝ → Ambient n → ℝ} {a : Jets n α T}

theorem continuous_jet (ha : ∀ t : Icc (0:ℝ) T, Represents (trace t a) (u t)) :
    Continuous (fun p : Icc (0:ℝ) T × Directions n => delta (u p.1) p.2.val) := by
  apply (a.continuous.comp (continuous_slabMk.comp
    (continuous_snd.prodMk continuous_fst))).congr
  exact fun p => (ha p.1).2 p.2

theorem continuous_value (ha : ∀ t : Icc (0:ℝ) T, Represents (trace t a) (u t)) :
    Continuous (fun p : Icc (0:ℝ) T × Directions n => u p.1 p.2.val) :=
  (continuous_jet ha).fst.snd.fst

theorem continuous_slice {w : Ambient n → ℝ} (hw : ∀ x : Directions n, ContDiffAt ℝ 2 w x.val) :
    Continuous (fun x : Directions n => w x.val) := (δ_cont hw).fst.snd.fst

theorem energy_deriv {D : Ambient n → Rate n} (hd : SmoothRate D)
    {c : Directions n → ℝ} (hc : Continuous c)
    (ha : ∀ t : Icc (0:ℝ) T, Represents (trace t a) (u t))
    (he : ∀ t : Icc (0:ℝ) T, ∀ x : Directions n, HasDerivWithinAt (fun r => u r x.val)
      (D x.val (delta (u t) x.val)) (Icc 0 T) t)
    (t : Icc (0:ℝ) T) :
    HasDerivWithinAt (fun r => ∫ x, c x * (u r x.val)^2 ∂area n)
      (2 * ∫ x, c x * u t x.val * D x.val (delta (u t) x.val) ∂area n) (Icc 0 T) t := by
  rw [← integral_const_mul]
  refine differentiate (G:=fun r x => 2 * (c x * u r x.val * D x.val (delta (u r) x.val)))
    (fun z hz => hc.mul ((continuous_slice (ha ⟨z,hz⟩).1).pow 2)) ?_ ?_ t
  · exact continuous_const.mul (((hc.comp continuous_snd).mul (continuous_value ha)).mul
      (((rate_cont hd).comp continuous_snd).clm_apply (continuous_jet ha)))
  · intro z hz x
    apply (((he ⟨z,hz⟩ x).pow 2).const_mul (c x)).congr_deriv
    norm_num
    ring

variable {ε x y l : ℝ} {G : Point 2 → ℝ} {v : Ambient 2 → ℝ}
    {U : ℝ → Ambient 2 → ℝ} {Y : Jets 2 α T}

theorem L_cont {w : Ambient 2 → ℝ} (hε : Small ε) (hx : x ∈ Icc 0 R)
    (A : Scalar.Operator (f ε) (fun _ => 1) G) (y : ℝ)
    (hw : ∀ z : Directions 2, ContDiffAt ℝ 2 w z.val) :
    Continuous (L G (base ε (x,y)) w) := by
  have hh := (rate_cont (rate_smooth hε hx A y)).clm_apply (δ_cont hw)
  simpa only [L,ParabolicCurvature.Analysis.rate] using! hh

private theorem moment_rhs (hε : Small ε) (hx : x ∈ Icc 0 R)
    (A : Scalar.Operator (f ε) (fun _ => 1) G)
    (hv : ∀ z : Directions 2, ContDiffAt ℝ 2 v z.val)
    (hl : ∀ z : Directions 2, L G (base ε (x,y)) v z = l * v z.val)
    (ha : ∀ t : Icc (0:ℝ) T, Represents (trace t Y) (U t))
    {F : Directions 2 → ℝ} (hF : Continuous F)
    (t : Icc (0:ℝ) T) :
    (∫ z, Counter.weight ε (x,y) z * v z.val * (L G (base ε (x,y)) (U t) z + F z) ∂area 2) =
      (l * (∫ z, Counter.weight ε (x,y) z * v z.val * U t z.val ∂area 2) +
           ∫ z, Counter.weight ε (x,y) z * v z.val * F z ∂area 2) := by
  have hc : Continuous (fun z : Directions 2 => Counter.weight ε (x,y) z * v z.val) :=
    (weight_cont hε hx y).mul (continuous_slice hv)
  have hc' : Continuous (fun z => Counter.weight ε (x,y) z * v z.val * L G (base ε (x,y)) (U t) z) :=
    hc.mul (L_cont hε hx A y (ha t).1)
  have hf' : Continuous (fun z => Counter.weight ε (x,y) z * v z.val * F z) := hc.mul hF
  simp only [mul_add]
  rw [integral_add (integrable_cont (area 2) hc') (integrable_cont (area 2) hf')]
  rw [symmetry hε hx A y hv (ha t).1,← integral_const_mul]
  apply congrArg (· + ∫ z, Counter.weight ε (x,y) z * v z.val * F z ∂area 2)
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  dsimp only
  rw [hl]
  ring

theorem moment_deriv (hε : Small ε) (hx : x ∈ Icc 0 R)
    (A : Scalar.Operator (f ε) (fun _ => 1) G)
    (hv : ∀ z : Directions 2, ContDiffAt ℝ 2 v z.val)
    (hl : ∀ z : Directions 2, L G (base ε (x,y)) v z = l * v z.val)
    (ha : ∀ t : Icc (0:ℝ) T, Represents (trace t Y) (U t))
    {F : Directions 2 → ℝ} (hF : Continuous F)
    (he : ∀ t : Icc (0:ℝ) T, ∀ z : Directions 2, HasDerivWithinAt (fun r => U r z.val)
      (L G (base ε (x,y)) (U t) z + F z) (Icc 0 T) t)
    (t : Icc (0:ℝ) T) :
    HasDerivWithinAt (fun r => ∫ z, Counter.weight ε (x,y) z * v z.val * U r z.val ∂area 2)
      (l * (∫ z, Counter.weight ε (x,y) z * v z.val * U t z.val ∂area 2) +
           ∫ z, Counter.weight ε (x,y) z * v z.val * F z ∂area 2) (Icc 0 T) t := by
  let c := Counter.weight ε (x,y)
  let d := rate G (base ε (x,y))
  let Φ (r : ℝ) (z : Directions 2) := c z * v z.val * (L G (base ε (x,y)) (U r) z + F z)
  have hc : Continuous (fun z : Directions 2 => c z * v z.val) :=
    (weight_cont hε hx y).mul (continuous_slice hv)
  have hd : Continuous (fun z : Directions 2 => d z.val) := rate_cont (rate_smooth hε hx A y)
  have hf : Continuous (fun p : Icc (0:ℝ) T × Directions 2 => Φ p.1 p.2) :=
    (hc.comp continuous_snd).mul (((hd.comp continuous_snd).clm_apply
      (continuous_jet ha)).add (hF.comp continuous_snd))
  rw [← moment_rhs hε hx A hv hl ha hF t]
  exact differentiate (μ:=area 2) (F:=fun r z => c z * v z.val * U r z.val)
    (fun z hz => hc.mul (continuous_slice (ha ⟨z,hz⟩).1)) hf
    (fun z hz a => (he ⟨z,hz⟩ a).const_mul _) t

theorem scalar_exp {m : ℝ → ℝ} (hT : 0 < T)
    (hm : ∀ t : Icc (0:ℝ) T, HasDerivWithinAt m (l * m t) (Icc 0 T) t)
    (t : Icc (0:ℝ) T) : m t = Real.exp (l * t) * m 0 := by
  let f (z : ℝ) := Real.exp (-(l*z)) * m z
  have hd (z : ℝ) (hz : z ∈ Icc 0 T) : HasDerivWithinAt f 0 (Icc 0 T) z := by
    have hh := ((((hasDerivAt_id' z).const_mul l).neg).exp).hasDerivWithinAt (s:=Icc 0 T)
    apply (hh.mul (hm ⟨z,hz⟩)).congr_deriv
    dsimp
    ring
  have he := constant_of_derivWithin_zero (f:=f) (fun z hz => (hd z hz).differentiableWithinAt)
    (fun z hz => (hd z (mem_Icc_of_Ico hz)).derivWithin
      (uniqueDiffOn_Icc hT z (mem_Icc_of_Ico hz))) _ t.prop
  simp [f,Real.exp_neg] at he
  rw [← he,mul_inv_cancel_left₀ (Real.exp_pos _).ne']

theorem scalar_linear {m : ℝ → ℝ} {C : ℝ} (hT : 0 < T)
    (hm : ∀ t : Icc (0:ℝ) T, HasDerivWithinAt m C (Icc 0 T) t)
    (t : Icc (0:ℝ) T) : m t = m 0 + t.val * C := by
  let f (z : ℝ) := m z - z*C
  have hd (z : ℝ) (hz : z ∈ Icc 0 T) : HasDerivWithinAt f 0 (Icc 0 T) z := by
    apply ((hm ⟨z,hz⟩).sub ((hasDerivAt_id' z).mul_const C).hasDerivWithinAt).congr_deriv
    ring
  have he := constant_of_derivWithin_zero (f:=f) (fun z hz => (hd z hz).differentiableWithinAt)
    (fun z hz => (hd z (mem_Icc_of_Ico hz)).derivWithin
      (uniqueDiffOn_Icc hT z (mem_Icc_of_Ico hz))) _ t.prop
  exact sub_eq_iff_eq_add.mp (by simpa only [f,zero_mul,sub_zero] using he)

end Orlicz.Counter.Time
