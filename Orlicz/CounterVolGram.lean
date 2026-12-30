import Orlicz.CounterVolGramSmooth
import Orlicz.CounterVolMetric

/-! # Positivity of the metric in translation coordinates -/

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Orlicz.Counter

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 650000

open scoped RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

variable {ε x y : ℝ} {p : ℝ × ℝ}

open Vol

theorem Gram_symm (ε : ℝ) (p : ℝ × ℝ) (i j : Fin 2) :
    Gram ε p i j = Gram ε p j i := by
  apply integral_congr_ae
  exact ae_of_all _ fun u => mul_right_comm _ _ _

theorem Hp_zero_pos (hε : Small ε) (u : Directions 2) : 0 < Hp ε 0 0 u :=
  lt_of_lt_of_le (by norm_num [R]) (Hp_bounds hε le_rfl 0 u).1

theorem weight_cont (h : ∀ u : Directions 2, 0 < Hp ε p.1 p.2 u) :
    Continuous (weight ε p) :=
  (g ε).continuous.div (Hp ε _ _).continuous fun u => (h u).ne'

theorem weight_pos (hε : Small ε) (h : ∀ u : Directions 2, 0 < Hp ε p.1 p.2 u)
    (u : Directions 2) : 0 < weight ε p u :=
  div_pos (g_pos hε u) (h u)

private theorem translation_square (hε : Small ε) (v : Directions 2 → ℝ)
    (hv : Continuous v) (u : Directions 2) (hu : v u ≠ 0) :
    0 < ∫ z, weight ε 0 z * v z * v z ∂area 2 := by
  have hp (z) := weight_pos (p:=0) hε (Hp_zero_pos hε) z
  have hw := weight_cont (p:=0) (Hp_zero_pos hε)
  exact ((hw.mul hv).mul hv).integral_pos_of_hasCompactSupport_nonneg_ne_zero (x:=u)
    (HasCompactSupport.of_compactSpace _) (fun z => by
      change 0 ≤ weight ε 0 z * v z * v z
      rw [mul_assoc,← sq]
      exact mul_nonneg (hp z).le (sq_nonneg _))
    (mul_ne_zero (mul_ne_zero (hp u).ne' hu) hu)

theorem Gram_zero_pos (hε : Small ε) : 0 < Gram ε 0 1 1 := by
  let z : Directions 2 := ⟨EuclideanSpace.single 1 1,by simp⟩
  apply translation_square hε (fun u => ⟪basis 0 1,u.val⟫)
    (continuous_const.inner continuous_subtypeVal) z
  rw [basis_inner_one]
  norm_num [z,R]

theorem Gram_zero_det (hε : Small ε) : 0 < (Gram ε 0).det := by
  let L (i : Fin 2) (u : Directions 2) := ⟪basis 0 i,u.val⟫
  let a := Gram ε 0 0 1
  let b := Gram ε 0 1 1
  let z : Directions 2 := ⟨EuclideanSpace.single 0 1,by simp⟩
  have hp : 0 < b := Gram_zero_pos hε
  have hl (i) : Continuous (L i) := continuous_const.inner continuous_subtypeVal
  have hi (i j) : Integrable (fun u => weight ε 0 u * L i u * L j u) (area 2) :=
    (((weight_cont (p:=0) (Hp_zero_pos hε)).mul (hl i)).mul (hl j)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he := translation_square hε (fun u => b * L 0 u - a * L 1 u)
    ((continuous_const.mul (hl 0)).sub (continuous_const.mul (hl 1))) z
    (by dsimp only [L]; rw [basis_inner_zero,basis_inner_one]; simpa [z] using hp.ne')
  have hh (u) : weight ε 0 u * (b * L 0 u - a * L 1 u) * (b * L 0 u - a * L 1 u) =
      (b^2 * (weight ε 0 u * L 0 u * L 0 u) -
        (2*a*b) * (weight ε 0 u * L 0 u * L 1 u)) + a^2 * (weight ε 0 u * L 1 u * L 1 u) := by
    ring
  simp_rw [hh] at he
  have hk : Integrable (fun u => b^2 * (weight ε 0 u * L 0 u * L 0 u) -
      (2*a*b) * (weight ε 0 u * L 0 u * L 1 u)) (area 2) :=
    ((hi 0 0).const_mul (b^2)).sub ((hi 0 1).const_mul (2*a*b))
  rw [integral_add hk ((hi 1 1).const_mul (a^2)),
    integral_sub ((hi 0 0).const_mul _) ((hi 0 1).const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul] at he
  change 0 < b^2 * Gram ε 0 0 0 - (2*a*b)*a + a^2*b at he
  apply pos_of_mul_pos_right _ hp.le
  rw [Matrix.det_fin_two,Gram_symm ε 0 1 0]
  change 0 < b * (Gram ε 0 0 0 * b - a * a)
  convert he using 1
  ring

theorem Hp_pos_near (hε : Small ε) :
    ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), ∀ u : Directions 2, 0 < Hp ε p.1 p.2 u := by
  obtain ⟨D,hD,hz,hd⟩ := gram_domain (z:=(ε,0)) (Hp_zero_pos hε)
  have hc : Continuous (fun p : ℝ × ℝ => (ε,p)) := continuous_const.prodMk continuous_id
  filter_upwards [hc.continuousAt (x:=0) |>.eventually (hD.mem_nhds hz)] with p hp
  exact hd (ε,p) hp

theorem Gram_regular (hε : Small ε) :
    ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), MetricData (Gram ε) p := by
  have hs (p : ℝ × ℝ) (h : ∀ u, 0 < Hp ε p.1 p.2 u) (i j : Fin 2) :
      ContDiffAt ℝ ∞ (fun q => Gram ε q i j) p :=
    (Gram_smooth h i j).comp (f:=fun q => (ε,q)) p (contDiffAt_const.prodMk contDiffAt_id)
  have h := hs 0 (Hp_zero_pos hε)
  filter_upwards [Hp_pos_near hε,
    ((det_smooth (B:=Gram ε) h).continuousAt.eventually (lt_mem_nhds (Gram_zero_det hε))),
    ((h 1 1).continuousAt.eventually (lt_mem_nhds (Gram_zero_pos hε)))] with p hp hd hv
  exact ⟨hs p hp,Gram_symm _ _ _ _,hd,hv⟩

theorem Gram_inverse_smooth (h : ∀ u : Directions 2, 0 < Hp ε p.1 p.2 u)
    (hd : (Gram ε p).det ≠ 0) (i j : Fin 2) :
    ContDiffAt ℝ ∞ (fun z : ℝ × ℝ × ℝ => (Gram z.1 z.2)⁻¹ i j) (ε,p) :=
  inv_entry_smooth (B:=fun z : ℝ × ℝ × ℝ => Gram z.1 z.2) (Gram_smooth h) hd i j

end Orlicz.Counter
