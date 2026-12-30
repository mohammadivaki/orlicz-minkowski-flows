import Orlicz.ChristoffelEvolution
import Orlicz.ChristoffelBarriers

/-! # The maximum principle in Steps 3 and 7 -/

noncomputable section

open Set Filter Topology
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open ParabolicCurvature ParabolicCurvature.Analysis ParabolicCurvature.Evolution

namespace Orlicz.Christoffel

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000

variable {n k : ℕ} {a b p t T : ℝ} {F : (Fin n → ℝ) → ℝ}
    {f : Ambient n → ℝ} {P : Point n → ℝ} {u : ℝ → Ambient n → ℝ}

theorem quotient_continuous (E : Speed k p f F P)
    (S : Analysis.Flow P (rootDomain n) (Icc 0 T) u) (ht : t ∈ Icc 0 T) :
    Continuous (fun q : Directions n × Icc (0:ℝ) t => quotient P u q.2 q.1.val) := by
  let j : Icc (0:ℝ) t → Icc (0:ℝ) T := Set.inclusion (Icc_subset_Icc_right ht.2)
  have hc : Continuous j := continuous_inclusion _
  have hd := S.dataContinuous.comp ((hc.comp continuous_snd).prodMk continuous_fst)
  have hm (q : Directions n × Icc (0:ℝ) t) := (S.eqn _ (j q.2).prop q.1).1
  simp only [quotient_val]
  exact (E.smooth.continuousOn.comp_continuous hd hm).div hd.fst.snd.fst
    (fun q => (hm q).2.1.ne')

/-- At a spatial extremum the drift vanishes. The two signs of α correspond
to upper and lower bounds on the quotient. -/
theorem quotient_extremum (E : Speed k p f F P) (H : Assumption51 F)
    (S : Analysis.Flow P (rootDomain n) (Icc 0 T) u) (ht : t ∈ Ioo 0 T)
    (x : Directions n) {α : ℝ}
    (hm : ∀ y : Directions n, α * quotient P u t y.val ≤ α * quotient P u t x.val) :
    let q := quotient P u t x.val
    ∃ d : ℝ, HasDerivAt (fun r => quotient P u r x.val) d t ∧
      α * d ≤ α * ((1+k-p)*(q+1)*q) := by
  let q := quotient P u t x.val
  let V (y : Ambient n) := radialSpeed P u t y - q * u t y
  have ht' := Ioo_subset_Icc_self ht
  have hp (y : Directions n) : 0 < u t y.val := (S.eqn _ ht' y).1.2.1
  have hz : V x.val = 0 := sub_eq_zero.mpr (div_mul_cancel₀ _ (hp x).ne').symm
  have hmax (y : Directions n) : α * V y.val ≤ α * V x.val := by
    have hh := mul_le_mul_of_nonneg_right (hm y) (hp y).le
    rw [mul_assoc,show quotient P u t y.val * u t y.val = radialSpeed P u t y.val
      from div_mul_cancel₀ _ (hp y).ne',mul_assoc] at hh
    rw [hz,mul_zero]
    unfold V
    rw [mul_sub,sub_nonpos]
    exact hh
  have he : Elliptic (Analysis.rate P (u t)) :=
    fun z => E.elliptic _ (S.eqn _ ht' z).1
  have hv := mixed_speed S.base (rootDomain_open n) E.smooth (fun r hr y => (S.eqn _ hr y).1)
  have hs : ContDiffAt ℝ 2 (radialSpeed P u t) x.val :=
    ((hv.slices _ ht').contDiffAt ((LabelFlow.offZero_open n).mem_nhds
      (LabelFlow.offZero_dir x))).of_le (by simp)
  have hV : ContDiffAt ℝ 2 V x.val :=
    hs.sub (contDiffAt_const.mul ((S.smooth ht' x).of_le (by simp)))
  have hb := at_max he hV hmax
  rw [hz,mul_zero,mul_zero] at hb
  refine ⟨_,eq_5_3 E H S ht x,?_⟩
  rw [mul_add,add_le_iff_nonpos_left,← mul_div_assoc]
  exact div_nonpos_of_nonpos_of_nonneg hb (hp x).le

theorem initial_quotients (E : Speed k p f F P) (B : Spheres P a b) :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ ∀ x : Directions n,
      P (data (fun _ => a) x.val) / a ∈ Icc m M := by
  let _ := directions_nonempty n
  have hc : Continuous (fun x : Directions n => data (fun _ => a) x.val) :=
    continuous_iff_continuousAt.mpr fun x =>
      (data_cd (s:=fun _ => a) (fun _ => contDiffAt_const) x).continuousAt.comp
        continuousAt_subtypeVal
  exact positive_range ((E.smooth.continuousOn.comp_continuous hc
    (ball_mem (rootDomain_contains n) B.inner)).div_const a)
    (fun x => div_pos (B.small x) B.inner)

theorem upper_quotient (E : Speed k p f F P) (H : Assumption51 F)
    (hp : (k:ℝ)+1 < p) (S : Analysis.Flow P (rootDomain n) (Icc 0 T) u)
    {M : ℝ} (hM : 0 < M) (hi : ∀ y : Directions n, quotient P u 0 y.val ≤ M)
    (ht : t ∈ Ico 0 T) (x : Directions n) : quotient P u t x.val ≤ M := by
  let w := fun r y => quotient P u r y - M
  have hc := (quotient_continuous E S (Ico_subset_Icc_self ht)).sub (continuous_const (y:=M))
  apply sub_nonpos.mp
  rw [← one_mul (quotient P u t x.val - M)]
  refine signed_maximum (u:=w) (a:=1) (C:=0) hc
    (fun y => by simpa [w] using hi y) ?_ ⟨t,ht.1,le_rfl⟩ x
  intro r hr y hw hm
  obtain ⟨d,hd,hq⟩ := quotient_extremum E H S ⟨hr.1,hr.2.trans_lt ht.2⟩ y
    (α:=1) (fun z => by simpa [w] using hm z)
  refine ⟨_,(hd.sub_const M).hasDerivWithinAt,?_⟩
  simp only [one_mul,zero_mul] at hq hw ⊢
  have hpos := hM.trans (sub_pos.mp hw)
  exact hq.trans_lt (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
    (by linarith only [hp]) (by positivity)) hpos)

/-- Strict positivity persists for every finite time. -/
theorem lower_quotient (E : Speed k p f F P) (H : Assumption51 F)
    (hp : (k:ℝ)+1 < p) (S : Analysis.Flow P (rootDomain n) (Icc 0 T) u)
    {m M : ℝ} (hm : 0 < m) (hM : 0 < M)
    (hi : ∀ y : Directions n, quotient P u 0 y.val ∈ Icc m M)
    (ht : t ∈ Ico 0 T) (x : Directions n) : 0 < quotient P u t x.val := by
  let C := (p - (1+k)) * (M+1)
  have hC : 0 < C := mul_pos (by linarith only [hp]) (by positivity)
  let l := fun r => m * Real.exp (-C * r)
  have hl (r) : 0 < l r := mul_pos hm (Real.exp_pos _)
  let w := fun r y => quotient P u r y - l r
  have hc : Continuous (fun q : Directions n × Icc (0:ℝ) t => w q.2 q.1.val) :=
    (quotient_continuous E S (Ico_subset_Icc_self ht)).sub (by unfold l; fun_prop)
  apply (hl t).trans_le
  apply sub_nonneg.mp
  suffices -(1:ℝ) * w t x.val ≤ 0 by simpa [w] using this
  refine signed_maximum (u:=w) (a:=-1) (C:=0) hc
    (fun y => by simpa [w,l] using (hi y).1) ?_ ⟨t,ht.1,le_rfl⟩ x
  intro r hr y hw hmax
  obtain ⟨d,hd,hq⟩ := quotient_extremum E H S ⟨hr.1,hr.2.trans_lt ht.2⟩ y
    (α:=-1) (fun z => by have h := hmax z; unfold w at h; linarith only [h])
  have dl : HasDerivAt l (-C*l r) r := by
    convert (((hasDerivAt_id' r).const_mul (-C)).exp.const_mul m) using 1
    ring
  refine ⟨_,(hd.sub dl).hasDerivWithinAt,?_⟩
  have ht' : r ∈ Ico 0 T := ⟨hr.1.le,hr.2.trans_lt ht.2⟩
  have hup := upper_quotient E H hp S hM (fun z => (hi z).2) ht' y
  have hnn : 0 ≤ quotient P u r y.val := by
    rw [quotient_val]
    have h₀ (z : Directions n) : -1 * P (data (u 0) z.val) ≤ 0 := by
      simp only [neg_one_mul,neg_nonpos]
      have h := hm.trans_le (hi z).1
      rw [quotient_val] at h
      have hu : 0 < u 0 z.val := (S.eqn 0 ⟨le_rfl,hr.1.le.trans ht'.2.le⟩ z).1.2.1
      simpa only [zero_mul] using ((lt_div_iff₀ hu).mp h).le
    have h := S.sign_before (rootDomain_open n) E.smooth E.elliptic h₀ hr.1 ht'.2 y
    exact div_nonneg (by simpa using h) (S.eqn r (Ico_subset_Icc_self ht') y).1.2.1.le
  have hlt : quotient P u r y.val < l r := by simpa [w] using hw
  have h1 := mul_lt_mul_of_pos_left hlt hC
  have h2 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add_left hup 1)
      (show 0 ≤ p-(1+k) by linarith only [hp])) hnn
  rw [zero_mul]
  unfold C at h1 ⊢
  linarith only [h1,h2,hq]

end Orlicz.Christoffel
