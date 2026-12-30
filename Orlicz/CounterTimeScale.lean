import Orlicz.CounterVolConstruction

/-! # The estimates on the arguments of the two flat functions -/

noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace Orlicz.Counter.Time

set_option maxHeartbeats 550000

variable {F : ℝ → Pair} {s x : ℝ}

theorem err_deriv (m : ℕ) (hs : 0 < s) :
    HasDerivAt (err m) (err (m+5) s * (4 - (m:ℝ) * s^4)) s := by
  cases m with
  | zero =>
    rw [show err 0 = eta by funext t; simp [err]]
    apply (eta_deriv hs).congr_deriv
    norm_num [err]
    ring
  | succ m =>
    have hd := (eta_deriv hs).mul ((hasDerivAt_inv hs.ne').pow (m+1))
    apply hd.congr_deriv
    simp only [Nat.cast_add,Nat.cast_one,Nat.succ_sub_one,err,Pi.pow_apply,pow_add]
    field_simp
    ring

theorem err_increasing (m : ℕ) :
    ∀ᶠ x in 𝓝[>] (0:ℝ), ∀ s, 0 < s → s ≤ x → err m s ≤ err m x := by
  have hc : Continuous (fun t : ℝ => (m:ℝ) * t^4) := by fun_prop
  have hh : ∀ᶠ t : ℝ in 𝓝[>] 0, (m:ℝ) * t^4 < 4 :=
    (hc.continuousWithinAt (x:=0) (s:=Ioi 0)).eventually (gt_mem_nhds (by norm_num))
  filter_upwards [hh] with t ht
  intro u hu hut
  rcases hut.eq_or_lt with he|hl
  · rw [he]
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope (err m)
    (fun s => err (m+5) s * (4 - (m:ℝ) * s^4)) hl
    (fun s hs => (err_deriv m (hu.trans_le hs.1)).continuousAt.continuousWithinAt)
    (fun s hs => err_deriv m (hu.trans hs.1))
  have hz' := hu.trans hz.1
  have hp := mul_pos (err_pos (m+5) hz') (sub_pos.mpr
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz'.le hz.2.le 4)
      (Nat.cast_nonneg m)).trans_lt ht))
  have hsub := (eq_div_iff (sub_pos.mpr hl).ne').mp he
  linarith [mul_pos hp (sub_pos.mpr hl)]

theorem pair_deriv (h : Perturbation F) (j : ℕ) (s : ℝ) :
    HasDerivAt (iteratedDeriv j F) (iteratedDeriv (j+1) F s) s := by
  rw [iteratedDeriv_succ]
  exact ((contDiff_iff_iteratedDeriv.mp h.smooth).2 _ (by simp) _).hasDerivAt

theorem pair_zero (h : Perturbation F) (j : ℕ) : ∀ s ≤ 0, iteratedDeriv j F s = 0 := by
  induction j with
  | zero => simpa using h.vanish
  | succ j ih =>
    intro s hs
    apply (uniqueDiffWithinAt_Iic s).eq_deriv _
      ((pair_deriv h j s).hasDerivWithinAt)
    exact (hasDerivAt_const s (0:Pair)).hasDerivWithinAt.congr
      (fun z hz => ih z (le_trans hz hs)) (ih s hs)

theorem decay_uniform (h : Perturbation F) (hd : Vol.Decay F) (j : ℕ) :
    ∃ (C : ℝ) (m : ℕ), 0 ≤ C ∧ ∀ᶠ x in 𝓝[>] (0:ℝ),
      ∀ s ≤ x, ‖iteratedDeriv j F s‖ ≤ C * err m x := by
  obtain ⟨C,m,hC,hb⟩ := hd j
  obtain ⟨b,hb',hc⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hb
  refine ⟨C,m,hC,?_⟩
  filter_upwards [Ioo_mem_nhdsGT hb',err_increasing m] with x hx he
  intro s hs
  rcases le_or_gt s 0 with hz|hz
  · rw [pair_zero h j s hz,norm_zero]
    exact mul_nonneg hC (err_pos _ hx.1).le
  exact (hc (show s ∈ Ioo 0 b from ⟨hz,hs.trans_lt hx.2⟩)).trans
    (mul_le_mul_of_nonneg_left (he s hz hs) hC)

def band (x : ℝ) := Icc (1-(R+x)) (1+(R+x))

theorem band_inside (hx : x < R) (hs : s ∈ band x) :
    s ∈ Ioo (1/2:ℝ) (3/2) := by
  unfold band at hs
  unfold R at hx hs
  constructor <;> linarith [hs.1,hs.2]

theorem J_iterated (h : Perturbation F) (j : ℕ) (s : ℝ) :
    iteratedDeriv j (J F) s = iteratedDeriv j F (s-1-R) 0 +
      (-1:ℝ)^j * iteratedDeriv j F (1-R-s) 1 := by
  induction j generalizing s with
  | zero => simp [J]
  | succ j ih =>
    have h₀ := (hasDerivAt_pi.mp (pair_deriv h j (s-1-R)) 0).comp s
      (((hasDerivAt_id' s).sub_const 1).sub_const R)
    have h₁ := (hasDerivAt_pi.mp (pair_deriv h j (1-R-s)) 1).comp s
      ((hasDerivAt_id' s).const_sub (1-R))
    rw [iteratedDeriv_succ (n:=j) (f:=J F)]
    apply ((h₀.add (h₁.const_mul ((-1:ℝ)^j))).congr_of_eventuallyEq
      (Eventually.of_forall ih) |>.congr_deriv _).deriv
    rw [pow_succ]
    ring

theorem J_decay (h : Perturbation F) (hd : Vol.Decay F) (j : ℕ) :
    ∃ (C : ℝ) (m : ℕ), 0 ≤ C ∧ ∀ᶠ x in 𝓝[>] (0:ℝ),
      ∀ s ∈ band x, |iteratedDeriv j (J F) s| ≤ C * err m x := by
  obtain ⟨C,m,hC,hb⟩ := decay_uniform h hd j
  refine ⟨2*C,m,by positivity,?_⟩
  filter_upwards [hb] with x hx
  intro s hs
  rw [J_iterated h]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,two_mul,add_mul]
  exact add_le_add ((norm_le_pi_norm _ (0:Fin 2)).trans (hx _ (by linarith [hs.2])))
    ((norm_le_pi_norm _ (1:Fin 2)).trans (hx _ (by linarith [hs.1])))

structure Scale (F : ℝ → Pair) (x d : ℝ) : Prop where
  positive : 0 ≤ d
  small : d ≤ 1
  first : ∀ s ∈ band x, |deriv (J F) s| ≤ d
  second : ∀ s ∈ band x, |deriv (deriv (J F)) s| ≤ d
  third : ∀ s ∈ band x, |deriv (deriv (deriv (J F))) s| ≤ d

theorem scales (h : Perturbation F) (hd : Vol.Decay F) :
    ∃ (C : ℝ) (m : ℕ), 0 < C ∧ ∀ᶠ x in 𝓝[>] (0:ℝ), Scale F x (C * err m x) := by
  obtain ⟨A,i,hA,ha⟩ := J_decay h hd 1
  obtain ⟨B,j,hB,hb⟩ := J_decay h hd 2
  obtain ⟨D,k,hD,hk⟩ := J_decay h hd 3
  let C := A+B+D+1
  let m := i+j+k
  have hc : 0 < C := by unfold C; positivity
  have hh := (err_tendsto m).const_mul C
  rw [mul_zero] at hh
  refine ⟨C,m,hc,?_⟩
  filter_upwards [ha,hb,hk,Ioo_mem_nhdsGT zero_lt_one,hh.eventually
    (gt_mem_nhds zero_lt_one)] with x ha hb hk hx hs
  have he {l : ℕ} (hl : l ≤ m) {E : ℝ} (hE : E ≤ C) :
      E * err l x ≤ C * err m x :=
    mul_le_mul hE (Vol.err_le hl hx.1 hx.2.le) (err_pos _ hx.1).le hc.le
  refine ⟨mul_nonneg hc.le (err_pos _ hx.1).le,hs.le,?_,?_,?_⟩
  · intro s hs
    simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using
      (ha s hs).trans (he (by unfold m; omega) (by unfold C; linarith))
  · intro s hs
    simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using
      (hb s hs).trans (he (by unfold m; omega) (by unfold C; linarith))
  · intro s hs
    simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using
      (hk s hs).trans (he (by unfold m; omega) (by unfold C; linarith))

end Orlicz.Counter.Time
