import Orlicz.CounterLip
import Orlicz.CounterTimeUnique

/-! # An estimate for the last unit of time -/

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

def t₀ {T : ℝ} (hT : 0 < T) : Icc (0:ℝ) T := ⟨0,le_rfl,hT.le⟩
def t₁ {T : ℝ} (hT : 0 < T) : Icc (0:ℝ) T := ⟨T,hT.le,le_rfl⟩

theorem solves.recover_linear (h : solves D a u) (hT : 0 < T)
    (hd : SmoothRate D) (he : Elliptic D) (hW : LinearSolves D W) (hB : Acts D B) :
    a = Time.linear B W (Static (trace (t₀ hT) a)) := by
  let v (t : ℝ) (x : Ambient 2) := u t x - u 0 x
  let F := B (Static (trace (t₀ hT) a))
  have hz : Represents (trace (t₀ hT) a) (u 0) := (h (t₀ hT)).1
  have hc : Continuous (fun q : S × Icc (0:ℝ) T => v q.2 q.1.val) :=
    ((continuous_value (fun t => (h t).1)).comp continuous_swap).sub
      ((continuous_slice hz.1).comp continuous_fst)
  have hf (x : S) (t : Icc (0:ℝ) T) :
      HasDerivWithinAt (fun r => v r x.val)
        (D x.val (delta (v t) x.val) + F (slabMk x t)) (Icc 0 T) t := by
    refine (((h t).2 x).sub_const (u 0 x.val)).congr_deriv ?_
    unfold F v
    rw [delta_sub ((h t).1.1 x) (hz.1 x),map_sub,hB,space_slabMk,Static_apply,space_slabMk,
      hz.2,sub_add_cancel]
  have hh := linear_unique hT hd he hW (w:=v) (fun _ => sub_self _)
    (fun t x => ((h t).1.1 x).sub (hz.1 x)) hc hf
  ext p : 1
  let x := p.val.space
  let t := slabTime p
  change trace t a x = _
  rw [(h t).1.2,linear_apply,HolderSpace.add_apply,Static_apply,hz.2]
  change _ = delta (u 0) x.val + W F (slabMk x t)
  rw [hh]
  unfold v
  rw [delta_sub ((h t).1.1 x) (hz.1 x),add_sub_cancel]

theorem solves.last (h : solves D a u) (hT : 0 < T)
    (hd : SmoothRate D) (he : Elliptic D) (hW : LinearSolves D W)
    {F : Round 2 α T} (hF : ∀ p : Cyl S T, F p = u p.val.time p.val.space.val) :
    trace (t₁ hT) (W F) = T • trace (t₁ hT) a := by
  let v (t : ℝ) (x : Ambient 2) := t * u t x
  have hc : Continuous (fun q : S × Icc (0:ℝ) T => v q.2 q.1.val) :=
    (continuous_subtypeVal.comp continuous_snd).mul
      ((continuous_value (fun t => (h t).1)).comp continuous_swap)
  have hf (x : S) (t : Icc (0:ℝ) T) :
      HasDerivWithinAt (fun r => v r x.val)
        (D x.val (delta (v t) x.val) + F (slabMk x t)) (Icc 0 T) t := by
    refine (((hasDerivAt_id' (t:ℝ)).hasDerivWithinAt).mul ((h t).2 x)).congr_deriv ?_
    unfold v
    rw [delta_smul ((h t).1.1 x),map_smul,hF,space_slabMk,time_slabMk,smul_eq_mul]
    ring
  have hh := linear_unique hT hd he hW (w:=v) (fun _ => zero_mul _)
    (fun t x => contDiffAt_const.mul ((h t).1.1 x)) hc hf
  ext x : 1
  rw [trace_apply,hh,HolderSpace.smul_apply,(h (t₁ hT)).1.2]
  exact delta_smul ((h (t₁ hT)).1.1 x) T

theorem smoothing {W : Solver 2 α 1} {B : Rates 2 α 1}
    (hα : 0 < α) (hα₁ : α < 1) (hd : SmoothRate D) (he : Elliptic D)
    (hW : LinearSolves D W) (hB : Acts D B) :
    ∃ d : ℝ, 0 < d ∧ ∀ {a : Jets 2 α 1} {u : ℝ → Ambient 2 → ℝ}, solves D a u →
      ∀ b : ℝ, 0 < b → ‖trace (t₀ zero_lt_one) a‖ ≤ b →
      (∀ t : Icc (0:ℝ) 1, energyOf (fun x => u t x.val) < d * b^2) →
      ‖trace (t₁ zero_lt_one) a‖ ≤ b/2 := by
  obtain ⟨K,hK,hl⟩ := lip_slab (α:=α) hd
  let M := K * (‖Time.linear B W‖ + 1)
  have hM : 0 < M := by unfold M; positivity
  let c := (1/2:ℝ)/(‖W‖+1)
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨e₀,he₀,hi⟩ := interpolate hα hα₁ hM hc
  obtain ⟨d,hp,hq⟩ := small_value hM he₀
  refine ⟨d,hp,?_⟩
  intro a u h b hb ht hv
  have ha : ‖a‖ ≤ (‖Time.linear B W‖+1)*b := by
    have hh := h.recover_linear zero_lt_one hd he hW hB
    conv_lhs => rw [hh]
    have hn := (Static (T:=1) (n:=2) (α:=α)).le_of_opNorm_le norm_Static
      (trace (t₀ zero_lt_one) a)
    rw [one_mul] at hn
    exact ((Time.linear B W).le_opNorm _).trans (mul_le_mul (le_add_of_nonneg_right zero_le_one)
      (hn.trans ht) (norm_nonneg _) (by positivity))
  let v (p : Cyl S 1) := u p.val.time p.val.space.val
  have hx (p q : Cyl S 1) : dist (v p) (v q) ≤ M*b*dist p q := by
    refine (hl h p q).trans ?_
    unfold M
    rw [mul_assoc K _ b]
    gcongr
  have hs (p : Cyl S 1) : |v p| ≤ e₀*b := by
    let t := slabTime p
    have hu (x y : S) : dist (u t x.val) (u t y.val) ≤ M*b*dist x y := by
      have hh := hx (slabMk x t) (slabMk y t)
      simpa only [v,slab_dist,space_slabMk,time_slabMk,sub_self,abs_zero,Real.sqrt_zero,add_zero]
        using hh
    exact hq b hb _ hu (hv t) p.val.space
  obtain ⟨F,hF,hb'⟩ := hi b hb v hx hs
  have hh := h.last zero_lt_one hd he hW hF
  rw [one_smul] at hh
  rw [← hh]
  have hw : (‖W‖+1)*c = 1/2 := mul_div_cancel₀ _ (by positivity)
  have hn := (trace (t₁ zero_lt_one) (n:=2) (α:=α)).le_of_opNorm_le (norm_trace _) (W F)
  rw [one_mul] at hn
  refine hn.trans (((W.le_opNorm _).trans (mul_le_mul (le_add_of_nonneg_right zero_le_one)
    hb' (norm_nonneg _) (by positivity))).trans_eq ?_)
  rw [← mul_assoc,hw]
  ring

end Spectrum
end Orlicz.Counter.Time
