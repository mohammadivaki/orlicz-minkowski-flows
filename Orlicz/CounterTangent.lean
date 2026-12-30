import Orlicz.CounterPlan

/-! # The derivative of the time map in translation coordinates -/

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


open Chart
variable {α : ℝ≥0} {T : ℝ} {w : Ambient 2 → ℝ} {b : Space 2 α}

variable {ε : ℝ} {p : ℝ × ℝ} {G : Point 2 → ℝ} {D : Ambient 2 → Rate 2}
  {W : Solver 2 α T} {B : Rates 2 α T}

theorem eigen_solution (hT : 0 < T) (hd : SmoothRate D) (he : Elliptic D)
    (hW : LinearSolves D W) (hB : Acts D B) (hb : Represents b w)
    (hm : ∀ x : Directions 2, D x.val (delta w x.val) = 2*w x.val) :
    trace (Spectrum.t₁ hT) (linear B W (Static b)) = Real.exp (2*T) • b := by
  let v (t : ℝ) (x : Ambient 2) := (Real.exp (2*t)-1)*w x
  let F := B (Static b)
  have hc : Continuous (fun q : Directions 2 × Icc (0:ℝ) T => v q.2 q.1.val) :=
    ((Real.continuous_exp.comp (continuous_const.mul
      (continuous_subtypeVal.comp continuous_snd))).sub continuous_const).mul
      ((continuous_slice hb.1).comp continuous_fst)
  have hf (x : Directions 2) (t : Icc (0:ℝ) T) :
      HasDerivWithinAt (fun r => v r x.val)
        (D x.val (delta (v t) x.val) + F (slabMk x t)) (Icc 0 T) t := by
    refine (((((hasDerivAt_id' (t:ℝ)).const_mul 2).exp.sub_const 1).mul_const
      (w x.val)).hasDerivWithinAt).congr_deriv ?_
    unfold F v
    rw [delta_smul (hb.1 x),map_smul,hB,space_slabMk,Static_apply,space_slabMk,
      hb.2,hm,smul_eq_mul]
    ring
  have hh := linear_unique hT hd he hW (w:=v) (fun _ => by simp [v])
    (fun _ x => contDiffAt_const.mul (hb.1 x)) hc hf
  ext x : 1
  rw [trace_apply,linear_apply,HolderSpace.add_apply,Static_apply,space_slabMk]
  change b x + W F _ = _
  rw [hh,HolderSpace.smul_apply,hb.2]
  unfold v
  rw [delta_smul (hb.1 x)]
  change delta w x.val + (Real.exp (2*T) - 1) • delta w x.val = _
  module

theorem vanish (hT : 0 < T) (hε : Small ε) (hx : p.1 ∈ Icc 0 R)
    (A : Scalar.Operator (f ε) (fun _ => 1) G)
    {a : Jets 2 α T} {u : ℝ → Ambient 2 → ℝ}
    (h : Spectrum.solves (rate G (base ε p)) a u) {v : Ambient 2 → ℝ}
    (hv : Newton.Smooth v) {l : ℝ} (hl : ∀ x : Directions 2, L G (base ε p) v x = l*v x.val)
    (hm : ∫ x, weight ε p x * v x.val * u 0 x.val ∂area 2 = 0) (t : Icc (0:ℝ) T) :
    ∫ x, weight ε p x * v x.val * u t x.val ∂area 2 = 0 := by
  let m (s : ℝ) := ∫ x, weight ε p x * v x.val * u s x.val ∂area 2
  have hd (s : Icc (0:ℝ) T) : HasDerivWithinAt m (l*m s) (Icc 0 T) s := by
    have hh := moment_deriv hε hx A (v:=v) (fun x => (hv x).of_le (by simp))
      (y:=p.2) hl (fun t => (h t).1) (F:=fun _ => 0) continuous_const
      (fun r x => by rw [add_zero]; exact (h r).2 x) s
    simp only [mul_zero,integral_zero,add_zero] at hh
    exact hh
  exact (scalar_exp hT hd t).trans ((congrArg (_ * ·) hm).trans (mul_zero _))

theorem projected_linear (hα : 0 < α) (hα₁ : α < 1) (hT : 0 < T) (hε : Small ε)
    (hx : p.1 ∈ Icc 0 R) (hg : Chart.Good ε p) (A : Scalar.Operator (f ε) (fun _ => 1) G)
    (hB : Acts (rate G (base ε p)) B) (hW : LinearSolves (rate G (base ε p)) W)
    (hb : Represents b w) (hp : Chart.P α ε p b = b) (t : Icc (0:ℝ) T) :
    Chart.P α ε p (trace t (linear B W (Static b))) = trace t (linear B W (Static b)) := by
  obtain ⟨u,hu,hs⟩ := homogeneous hb hW hB
  obtain ⟨hm,hk⟩ := (P_fixed_rep hα hα₁.le hε hg hb).mp hp
  rw [P_fixed_rep hα hα₁.le hε hg (hs t).1]
  constructor
  · have he (x : Directions 2) : weight ε p x * base ε p x.val = g ε x := by
      rw [weight,show base ε p x.val = Hp ε p.1 p.2 x from rfl,div_mul_cancel₀ _ (hg.hp x).ne']
    have hv (x : Directions 2) : L G (base ε p) (base ε p) x = 2*base ε p x.val :=
      growing hε hx A p.2 x
    have hh := vanish hT hε hx A hs (base_smooth ε p) hv (by simp_rw [he,hu]; exact hm) t
    simpa only [he] using hh
  intro i
  have hv (x : Directions 2) : L G (base ε p) (fun z => ⟪basis p i,z⟫) x =
      0 * ⟪basis p i,x.val⟫ :=
    (translation hε hx A p.2 _ x).trans (zero_mul _).symm
  exact vanish hT hε hx A hs (v:=fun z => ⟪basis p i,z⟫)
    (fun _ => contDiffAt_const.inner ℝ contDiffAt_id) hv (by rw [hu]; exact hk i) t

theorem tangent_evolution (hα : 0 < α) (hα₁ : α < 1) (hT : 0 < T) (A : Plan α T)
    {ε : ℝ} (hε : Small ε) {p : ℝ × ℝ} (hx : p.1 ∈ Ico 0 R) (hg : Chart.Good ε p)
    (hB : Acts (rate (A.G ε) (base ε p)) (A.B (ε,p)))
    (hW : LinearSolves (rate (A.G ε) (base ε p)) (A.W (ε,p)))
    (β : ℝ) (b : Space 2 α) (hb : ∃ w, Represents b w) (hp : Chart.P α ε p b = b) :
    Chart.tangent α ε p (trace (Spectrum.t₁ hT)
      (linear (A.B (ε,p)) (A.W (ε,p)) (Static (β • Chart.lift α ε p + b)))) =
      ((0,0),Real.exp (2*T)*β,trace (Spectrum.t₁ hT)
        (linear (A.B (ε,p)) (A.W (ε,p)) (Static b))) := by
  obtain ⟨w,hw⟩ := hb
  have hx' := Ico_subset_Icc_self hx
  have hh := projected_linear hα hα₁ hT hε hx' hg (A.operator hε) hB hW hw hp (Spectrum.t₁ hT)
  have hc := eigen_solution hT (rate_smooth hε hx' (A.operator hε) p.2)
    (rate_elliptic hε hx' (A.operator hε) p.2) hW hB (lift_rep hα hα₁.le ε p)
    (fun x => growing hε hx' (A.operator hε) p.2 x)
  rw [map_add Static,map_smul Static,map_add (linear _ _),map_smul (linear _ _),
    map_add (trace _),map_smul (trace _),hc,smul_smul,mul_comm β]
  exact tangent_seed hα hα₁.le hε hg _ hh

end Orlicz.Counter.Time
