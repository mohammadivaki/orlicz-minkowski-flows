import Orlicz.CounterVolTarget

/-! # The cap integral and its first derivatives -/

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Orlicz.Counter

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 650000

namespace Vol

variable {a b d x y z : ℝ} {K M : Phase → Pair} {F : ℝ → Pair} {B : ℝ × ℝ → Mat}
    {j : ℕ}

def moment (K : Phase → Pair) (F : ℝ → Pair) (x y : ℝ) :=
  ∫ s in (0:ℝ)..x, row (K (x,y,x-s)) (F s)

def edge (K : Phase → Pair) (F : ℝ → Pair) (x y : ℝ) :=
  row (K (x,y,0)) (F x)

def partialX (K : Phase → Pair) (F : ℝ → Pair) (x y : ℝ) :=
  moment (kx K) F x y + edge K F x y

def partialY (K : Phase → Pair) (F : ℝ → Pair) := moment (ky K) F

theorem row_derivative {h : ℝ → Pair} {v : Pair} (hh : HasDerivAt h v x) (w : Pair) :
    HasDerivAt (fun t => row (h t) w) (row v w) x := by
  simpa only [Function.comp_apply,map_zero,add_zero] using
    (row.hasFDerivAt.comp_hasDerivAt x hh).clm_apply (hasDerivAt_const _ w)

theorem moment_y (hK : ContDiff ℝ (j+1 : ℕ) K) (hF : Continuous F)
    (hx : 0 < x) (y : ℝ) :
    HasDerivAt (moment K F x) (partialY K F x y) y := by
  have hc : Continuous (fun p : ℝ × ℝ => (x,p.1,x-p.2)) := by fun_prop
  refine fixed (f:=fun t s => row (K (x,t,x-s)) (F s))
    (g:=fun t s => row (ky K (x,t,x-s)) (F s)) univ_mem hx.le
    ((row.continuous.comp (hK.continuous.comp hc)).clm_apply
      (hF.comp continuous_snd)).continuousOn
    ((row.continuous.comp ((ky_smooth hK).continuous.comp hc)).clm_apply
      (hF.comp continuous_snd)).continuousOn ?_
  exact fun _ _ _ _ => row_derivative (y_deriv hK _ _ _) _

theorem moment_x (hK : ContDiff ℝ (j+1 : ℕ) K) (hF : Continuous F)
    (hx : 0 < x) (y : ℝ) :
    HasDerivAt (fun t => moment K F t y) (partialX K F x y) x := by
  have hc : Continuous (fun p : ℝ × ℝ => (p.1,y,p.1-p.2)) := by fun_prop
  have hd := moving (f:=fun t s => row (K (t,y,t-s)) (F s))
    (g:=fun t s => row (kx K (t,y,t-s)) (F s))
    (show x ∈ Ioo 0 (x+1) from ⟨hx,lt_add_one _⟩)
    ((row.continuous.comp (hK.continuous.comp hc)).clm_apply
      (hF.comp continuous_snd)).continuousOn
    ((row.continuous.comp ((kx_smooth hK).continuous.comp hc)).clm_apply
      (hF.comp continuous_snd)).continuousOn
    (fun _ _ _ _ => row_derivative (x_deriv hK _ _ _) _)
  rw [sub_self] at hd
  exact hd

theorem integrable (hK : Continuous K) (hF : Continuous F) (x y : ℝ) :
    IntervalIntegrable (fun s => row (K (x,y,x-s)) (F s)) volume 0 x :=
  ((row.continuous.comp (hK.comp (show Continuous (fun s => (x,y,x-s)) by fun_prop))).clm_apply
    hF).intervalIntegrable _ _

theorem gamma_cont (a : ℝ) (hx : 0 < x) : ContinuousAt (deriv (gamma a)) x := by
  have hc : ContinuousAt (fun t => a * (Real.cos (Real.log t) * t⁻¹)) x :=
    continuousAt_const.mul ((Real.hasDerivAt_log hx.ne').cos.continuousAt.mul
      (continuousAt_id.inv₀ hx.ne'))
  apply hc.congr
  filter_upwards [lt_mem_nhds hx] with t ht
  exact (gamma_deriv a ht).deriv.symm

theorem graph_kernel (hK : ContDiff ℝ (j+1 : ℕ) K) (a : ℝ) (hx : 0 < x) (s : ℝ) :
    HasDerivAt (fun t => K (t,gamma a t,t-s))
      (kx K (x,gamma a x,x-s) + deriv (gamma a) x • ky K (x,gamma a x,x-s)) x := by
  have hg := gamma_deriv a hx
  rw [hg.deriv]
  apply ((hK.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt
    (f:=fun t => (t,gamma a t,t-s)) x ((hasDerivAt_id' _).prodMk
      (hg.prodMk ((hasDerivAt_id' _).sub_const s)))).congr_deriv
  rw [kx,ky,← map_smul,← map_add]
  simp [Prod.smul_mk,Prod.mk_add_mk]

theorem graph_derivative (hK : ContDiff ℝ (j+1 : ℕ) K) (hF : Continuous F)
    (a : ℝ) (hx : 0 < x) :
    HasDerivAt (fun t => moment K F t (gamma a t))
      (partialX K F x (gamma a x) + deriv (gamma a) x * partialY K F x (gamma a x)) x := by
  let G := fun p : ℝ × ℝ => (p.1,gamma a p.1,p.1-p.2)
  let S := Ioo 0 (x+1) ×ˢ Icc 0 (x+1)
  have hc : ContinuousOn G S := by
    intro p hp
    apply ContinuousAt.continuousWithinAt
    exact (continuousAt_fst.prodMk_nhds
      (((gamma_deriv a hp.1.1).continuousAt.comp continuousAt_fst).prodMk_nhds
        (continuousAt_fst.sub continuousAt_snd)))
  have hγ : ContinuousOn (fun p : ℝ × ℝ => deriv (gamma a) p.1) S :=
    fun p hp => ((gamma_cont a hp.1.1).comp continuousAt_fst).continuousWithinAt
  have hi (L : Phase → Pair) (hl : Continuous L) :
      ContinuousOn (fun p => row (L (G p)) (F p.2)) S :=
    ((row.continuous.comp hl).comp_continuousOn hc).clm_apply (hF.comp continuous_snd).continuousOn
  have hh (t) (ht : t ∈ Ioo 0 (x+1)) (s : ℝ) :
      HasDerivAt (fun r => row (K (r,gamma a r,r-s)) (F s))
        (row (kx K (t,gamma a t,t-s)) (F s) +
          deriv (gamma a) t * row (ky K (t,gamma a t,t-s)) (F s)) t := by
    apply (row_derivative (graph_kernel hK a ht.1 s) (F s)).congr_deriv
    rw [map_add,map_smul]
    rfl
  have hd := moving (f:=fun t s => row (K (t,gamma a t,t-s)) (F s))
    (g:=fun t s => row (kx K (t,gamma a t,t-s)) (F s) +
          deriv (gamma a) t * row (ky K (t,gamma a t,t-s)) (F s))
    (show x ∈ Ioo 0 (x+1) from ⟨hx,lt_add_one _⟩)
    (hi _ hK.continuous) ((hi _ (kx_smooth hK).continuous).add
      (hγ.mul (hi _ (ky_smooth hK).continuous))) (fun _ ht _ _ => hh _ ht _)
  apply hd.congr_deriv
  rw [intervalIntegral.integral_add (integrable (kx_smooth hK).continuous hF _ _)
      ((integrable (ky_smooth hK).continuous hF _ _).const_mul _),
    intervalIntegral.integral_const_mul,sub_self,add_right_comm]
  rfl

end Vol

end Orlicz.Counter
