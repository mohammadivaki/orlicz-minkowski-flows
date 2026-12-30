import Orlicz.CounterVolTransverse
import Orlicz.CounterVolGram
import Orlicz.CounterCaps

/-! # The speed perturbation and its support near the two thresholds -/

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Orlicz.Counter

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 650000

namespace Vol

variable {a b d x y z C : ℝ} {K : Phase → Pair} {F : ℝ → Pair} {B : ℝ × ℝ → Mat}

variable {ε : ℝ} {M : CapKernel}

theorem board_near {P : ℝ × ℝ → Prop} (h : ∀ᶠ p in 𝓝 0, P p) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ p ∈ board a a, P p := by
  obtain ⟨r,hr,hp⟩ := Metric.eventually_nhds_iff.mp h
  filter_upwards [Ioo_mem_nhdsGT (show 0 < r/2 by positivity)] with a ha
  intro p h
  apply hp
  rw [dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_lt_iff]
  obtain ⟨⟨hl,hu⟩,⟨hv,hw⟩⟩ := h
  constructor <;> rw [abs_lt] <;> constructor <;> linarith [ha.2]

def Active (ε : ℝ) (K : Phase → Pair) (p : ℝ × ℝ) : Prop :=
  MetricData (Gram ε) p ∧ capDet K p ≠ 0 ∧
  ∀ F : ℝ → Pair, Perturbation F → 0 ≤ p.1 → W ε F p.1 p.2 = moment K F p.1 p.2

theorem active (hε : Small ε) (hV : Represents ε M)
    (hD : ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), capDet M p ≠ 0)
    (he : ∀ x y t, 0 ≤ t → K (x,y,t) = M (x,y,t)) :
    ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), Active ε K p := by
  filter_upwards [Gram_regular hε,hV,hD] with p hp hv hd
  refine ⟨hp,?_,fun F hF hx => ?_⟩
  · simpa only [capDet,he _ _ _ le_rfl] using hd
  rw [hv hx _ hF.smooth.continuous hF.vanish]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hx]
  intro s hs
  simp only [row_apply,he _ _ _ (sub_nonneg.mpr hs.2)]

theorem active_invertible (ha : 0 < a) (h : ∀ p ∈ board a b, Active ε K p)
    (hK : ContDiff ℝ (3:ℕ) K) : Invertible b (two a K) := by
  intro p hp
  have ha' : point a p ∈ board a b := by
    refine ⟨hp.1,?_⟩
    change a * p.2.1 ∈ Icc (-(2*a)) (2*a)
    obtain ⟨hl,hu⟩ := hp.2.1
    constructor <;> nlinarith
  have hd := (h _ ha').2.1
  unfold capDet at hd
  rw [derivative_entry (j:=2) hK,derivative_entry (j:=2) hK] at hd
  simp only [two,arg,sub_self]
  exact rows_invertible _ _ hd

theorem system_rows (hK : ContDiff ℝ (3:ℕ) K) (hM : Extends M)
    (he : ∀ x y t, 0 ≤ t → K (x,y,t) = M (x,y,t)) (a b : ℝ) (j : ℕ) :
    ∃ L, Kernel b j L ∧ TraceEq b L (two a K) := by
  obtain ⟨N,hN,h⟩ := hM (j+1)
  exact ⟨two a N,fun _ _ => (two_smooth a hN).contDiffAt,
    transfer_rows (j:=j) (k:=2) a hN hK fun x y t ht =>
      (h x y t ht).trans (he x y t ht).symm⟩

theorem restrict_solution {G : ℝ → Pair} {L : Phase × ℝ → Op Pair} {H : Phase → Pair}
    (h : Solution b F) (hp : prescribes b L F H) (he : G =ᶠ[𝓝 0] F) :
    ∃ d : ℝ, 0 < d ∧ d < b ∧ EqOn G F (Icc 0 d) ∧ prescribes d L G H := by
  obtain ⟨r,hr,hr'⟩ := Metric.eventually_nhds_iff.mp he
  obtain ⟨d,hd,hd'⟩ := exists_between (lt_min hr h.pos)
  have he' : EqOn G F (Icc 0 d) := fun t ht => hr' (by
    rw [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact ht.2.trans_lt (lt_min_iff.mp hd').1)
  have hdb := (lt_min_iff.mp hd').2
  refine ⟨d,hd,hdb,he',?_⟩
  intro t ht
  apply (hp _ (Ioo_subset_Ioo_right hdb.le ht)).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hx.1.le]
  intro s hs
  simp only [he' (Icc_subset_Icc_right hx.2.le hs)]

def Decay (F : ℝ → Pair) :=
  ∀ j : ℕ, ∃ (D : ℝ) (m : ℕ), 0 ≤ D ∧
    ∀ᶠ x in 𝓝[>] (0:ℝ), ‖iteratedDeriv j F x‖ ≤ D * err m x

theorem build (hε : Small ε) (hK : ContDiff ℝ (3:ℕ) K) (hM : Extends M)
    (he : ∀ x y t, 0 ≤ t → K (x,y,t) = M (x,y,t)) (ha : 0 < a)
    (h : ∀ p ∈ board a a, Active ε K p) :
    ∃ (d : ℝ) (G : ℝ → Pair), d < a ∧ Perturbation G ∧ Decay G ∧ Plan a d K G (Gram ε) := by
  have hg := graph_box ha (fun _ hp => (h _ hp).1)
  obtain ⟨b,F,hb,S,hs⟩ := system ha (active_invertible ha h hK)
    (fun _ => target_smooth hg) (system_rows hK hM he a a)
  obtain ⟨F',hF',hz',he'⟩ := S.extend
  obtain ⟨G,hG,hp,_⟩ := speed_exists hε hF' hz'
  have hg' : G =ᶠ[𝓝 0] F := (show G =ᶠ[𝓝 0] F' from hG).trans he'
  obtain ⟨d,hd,hdb,hgF,hS⟩ := restrict_solution S hs hg'
  obtain ⟨D,hD,hf⟩ := S.bound
  refine ⟨d,G,hdb.trans hb,hp,?_,ha,hdb.le.trans S.size,hd,?_,hK,hp.smooth.continuous,
    ⟨D,hD,?_⟩,hS⟩
  · intro j
    obtain ⟨C,m,hc,hC⟩ := S.derivative_bound j
    refine ⟨C,m,hc,?_⟩
    filter_upwards [Ioo_mem_nhdsGT hd] with x hx
    have hu : G =ᶠ[𝓝 x] F := (eventually_mem_set.mpr
      (Icc_mem_nhds hx.1 hx.2)).mono fun _ ht => hgF ht
    rw [hu.iteratedDeriv_eq]
    exact hC _ (Ioo_subset_Ioo_right hdb.le hx)
  · exact fun p hp => (h p ⟨Icc_subset_Icc_right (hdb.trans hb).le hp.1,hp.2⟩).1
  · intro t ht
    rw [hgF (Ioo_subset_Icc_self ht)]
    exact hf _ (Ioo_subset_Ioo_right hdb.le ht)

theorem agree (ha : 0 < a) (h : ∀ p ∈ board a a, Active ε K p)
    (hF : Perturbation F) :
    ∀ᶠ x in 𝓝[>] (0:ℝ), ∀ y, |y-gamma a x| ≤ ell x →
      U (Gram ε) (W ε F) x y = velocity (Gram ε) K F x y := by
  filter_upwards [Ioo_mem_nhdsGT ha,ell_tendsto.eventually (gt_mem_nhds ha)] with t ht hu
  intro y hy
  have hh : y ∈ Ioo (-(2*a)) (2*a) := by
    obtain ⟨hl,hr⟩ := abs_lt.mp (hy.trans_lt hu)
    obtain ⟨h0,h1⟩ := abs_le.mp (graph_angle a t ha)
    constructor <;> linarith
  have h1 : (fun x => W ε F x y) =ᶠ[𝓝 t] (fun x => moment K F x y) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
    exact (h (x,y) ⟨Ioo_subset_Icc_self hx,Ioo_subset_Icc_self hh⟩).2.2 F hF hx.1.le
  have h2 : W ε F t =ᶠ[𝓝 y] moment K F t := by
    filter_upwards [isOpen_Ioo.mem_nhds hh] with z hz
    exact (h (t,z) ⟨Ioo_subset_Icc_self ht,Ioo_subset_Icc_self hz⟩).2.2 F hF ht.1.le
  rw [velocity,U,U,h1.deriv_eq,h2.deriv_eq]

end Vol

end Orlicz.Counter
