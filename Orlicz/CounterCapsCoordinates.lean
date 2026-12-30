import Orlicz.CounterCapsInverse

/-! # The cap and the disk in the new coordinates -/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace Orlicz.Counter

set_option maxHeartbeats 600000
set_option synthInstance.maxSize 1024

variable {ε : ℝ} {p : Param} {u : Ambient 2} {z : Plane}

def Good (ε : ℝ) (p : Param) (u : Ambient 2) : Prop :=
  0 < ⟪e p.2,u⟫ ∧ 0 < eqScale p u ∧ 0 < latScale ε p u

theorem good_near (ε : ℝ) :
    ∀ᶠ q : Param × Ambient 2 in 𝓝 (0,e 0), Good ε q.1 q.2 := by
  have hc : Continuous (fun q : Param × Ambient 2 => ⟪e q.1.2,q.2⟫) :=
    (e_smooth.continuous.comp continuous_fst.snd).inner continuous_snd
  have hd : ContinuousAt (fun q : Param × Ambient 2 => eqScale q.1 q.2) (0,e 0) := by
    have ht : Continuous (fun q : Param × Ambient 2 => 2 * (R+q.1.1)) := by fun_prop
    have hn : Continuous (fun q : Param × Ambient 2 => 1+⟪e q.1.2,q.2⟫) := continuous_const.add hc
    exact ht.continuousAt.div hn.continuousAt
      (by norm_num [real_inner_self_eq_norm_sq,norm_e])
  have he : ContinuousAt (fun q : Param × Ambient 2 => latScale ε q.1 q.2) (0,e 0) :=
    hd.sub (by fun_prop)
  have ha : eqScale 0 (e 0) = R := by simpa using eqScale_e 0
  have hb : latScale ε 0 (e 0) = R := by simpa using latScale_e ε 0
  exact ((hc.tendsto (0,e 0)).eventually (lt_mem_nhds (by
    norm_num [real_inner_self_eq_norm_sq,norm_e]))).and
    ((hd.eventually (lt_mem_nhds (by norm_num [ha,R]))).and
      (he.eventually (lt_mem_nhds (by norm_num [hb,R]))))

theorem front_cont (ε : ℝ) :
    ContinuousAt (fun q : Param × Ambient 2 => front ε q.1 q.2) (0,e 0) := by
  have ha := (scales_smooth ε).1
  have hb := (scales_smooth ε).2
  apply ContDiffAt.continuousAt (𝕜 := ℝ) (n := ω)
  apply (contDiffAt_piLp 2).mpr
  intro i
  fin_cases i <;> simp [front,across] <;> fun_prop

theorem norm_expand (y : ℝ) (u : Ambient 2) :
    ⟪e y,u⟫^2 + across y u ^ 2 + u 2 ^ 2 = ‖u‖^2 := by
  rw [← basisPoint_norm,basisPoint_expand]

theorem back_front (h : Good ε p u) (hu : ‖u‖ = 1) :
    back ε p (front ε p u) u = u := by
  have ha : Real.sqrt (eqScale p u) ≠ 0 := (Real.sqrt_pos.mpr h.2.1).ne'
  have hb : Real.sqrt (latScale ε p u) ≠ 0 := (Real.sqrt_pos.mpr h.2.2).ne'
  have hc : 1 - across p.2 u ^ 2 - u 2 ^ 2 = ⟪e p.2,u⟫ ^ 2 := by
    have hh := norm_expand p.2 u
    rw [hu,one_pow] at hh
    linarith
  simp [back,front,mul_div_cancel_left₀ _ ha,mul_div_cancel_left₀ _ hb,hc,
    Real.sqrt_sq h.1.le, basisPoint_expand]

theorem front_back (h : Good ε p u) (he : u = back ε p z u) :
    front ε p u = z ∧ ‖u‖ = 1 := by
  let a := z 0 / Real.sqrt (eqScale p u)
  let b := z 1 / Real.sqrt (latScale ε p u)
  let c := Real.sqrt (1-a^2-b^2)
  have ha : Real.sqrt (eqScale p u) ≠ 0 := (Real.sqrt_pos.mpr h.2.1).ne'
  have hb : Real.sqrt (latScale ε p u) ≠ 0 := (Real.sqrt_pos.mpr h.2.2).ne'
  have h₁ : across p.2 u = a := (congrArg (across p.2) he).trans (basisPoint_across p.2 c a b)
  have h₂ : u 2 = b := (congrArg (fun w : Ambient 2 => w 2) he).trans
    (by change basisPoint p.2 c a b 2 = b; simp [basisPoint])
  have h₃ : ⟪e p.2,u⟫ = c :=
    (congrArg (fun w => ⟪e p.2,w⟫) he).trans (basisPoint_along p.2 c a b)
  constructor
  · ext i
    fin_cases i <;> simp [front,h₁,h₂,a,b,mul_div_cancel₀ _ ha,mul_div_cancel₀ _ hb]
  · have hc : 0 < Real.sqrt (1-a^2-b^2) := h.1.trans_eq h₃
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [← norm_expand p.2,h₁,h₂,h₃,show c^2 = 1-a^2-b^2 from
      Real.sq_sqrt (Real.sqrt_pos.mp hc).le]
    ring

theorem front_norm (v : Directions 2) (h : Good ε p v.val) :
    ‖front ε p v.val‖ ^ 2 / 2 = deficit ε p.1 p.2 v := by
  have hn := norm_expand p.2 v.val
  rw [norm_dir,one_pow] at hn
  have hc : across p.2 v.val ^ 2 + v.val 2 ^ 2 =
      (1+⟪e p.2,v.val⟫)*(1-⟪e p.2,v.val⟫) := by linarith
  have hd : eqScale p v.val * (1+⟪e p.2,v.val⟫) = 2*(R+p.1) :=
    div_mul_cancel₀ _ (by linarith [h.1])
  have hh := congrArg (fun a => eqScale p v.val * a) hc
  change eqScale p v.val * _ = eqScale p v.val * (_ * _) at hh
  rw [← mul_assoc,hd] at hh
  rw [plane_norm]
  simp only [front, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow]
  rw [Real.sq_sqrt h.2.1.le, Real.sq_sqrt h.2.2.le]
  unfold deficit cubic latScale
  linarith

namespace Chart

variable (C : Chart ε)

theorem at_zero : C.ψ 0 = e 0 :=
  C.fixed.self_of_nhds.trans (back_zero ε 0 _)

theorem center_eq :
    ∀ᶠ p in 𝓝 (0 : Param), C.ψ (p,0) = e p.2 := by
  have ht : Tendsto (fun p : Param => ((p,(0:Plane)),e p.2)) (𝓝 0) (𝓝 center) :=
    (tendsto_id.prodMk_nhds tendsto_const_nhds).prodMk_nhds
      (e_smooth.continuous.continuousAt.tendsto.comp continuous_snd.continuousAt.tendsto)
  filter_upwards [ht.eventually C.unique] with p hp
  exact hp (back_zero ε p (e p.2)).symm

theorem inverse : ∀ᶠ q in 𝓝 (0 : Param × Plane),
    front ε q.1 (C.ψ q) = q.2 ∧ ‖C.ψ q‖ = 1 ∧ Good ε q.1 (C.ψ q) := by
  have ht : Tendsto (fun q => (q.1,C.ψ q)) (𝓝 (0 : Param × Plane)) (𝓝 (0,e 0)) := by
    rw [← C.at_zero]
    exact (continuous_fst.prodMk C.smooth.continuous).tendsto _
  filter_upwards [ht.eventually (good_near ε),C.fixed] with q hq hf
  exact ⟨(front_back hq hf).1, (front_back hq hf).2,hq⟩

theorem reverse : ∀ᶠ q : Param × Ambient 2 in 𝓝 (0,e 0), ‖q.2‖ = 1 →
    C.ψ (q.1,front ε q.1 q.2) = q.2 ∧ Good ε q.1 q.2 := by
  have ht : Tendsto (fun q : Param × Ambient 2 => ((q.1,front ε q.1 q.2),q.2))
      (𝓝 (0,e 0)) (𝓝 center) := by
    have h₀ : front ε 0 (e 0) = 0 := front_e ε 0
    simpa only [center,h₀] using!
      ((continuousAt_fst.prodMk (front_cont ε)).prodMk continuousAt_snd).tendsto
  filter_upwards [ht.eventually C.unique,good_near ε] with q hq hg hu
  exact ⟨hq (back_front hg hu).symm,hg⟩

end Chart

end Orlicz.Counter
