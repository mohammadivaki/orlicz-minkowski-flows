import Orlicz.CounterFlat

/-! # The two-dimensional Poincaré–Miranda theorem used in the shooting argument

On a sufficiently fine grid, if there is no zero, one component has constant
sign on each cell. The sum of the signed crossings on its four edges is zero.
Summation cancels the interior edges and leaves one crossing on the boundary.
-/

noncomputable section
open Set Filter Topology Finset
namespace Orlicz.Counter

def square : Set (ℝ × ℝ) := Set.Icc (-1) 1 ×ˢ Set.Icc (-1) 1

theorem square_compact : IsCompact square := isCompact_Icc.prod isCompact_Icc

def Faces (G : ℝ × ℝ → ℝ × ℝ) :=
  ∀ p ∈ square, (|p.1| = 1 → (G p).1 = p.1) ∧ (|p.2| = 1 → (G p).2 = p.2)

private def side (a : ℝ) : ℝ := if 0 < a then 1 else 0

private theorem side_eq {a b d : ℝ} (ha : d ≤ |a|) (h : |a - b| < d) :
    side b = side a := by
  unfold side
  rcases le_or_gt a 0 with h'|h'
  · rw [abs_of_nonpos h'] at ha
    rw [ite_eq_right (by linarith [(abs_lt.mp h).1] : ¬ 0 < b), ite_eq_right (not_lt.mpr h')]
  · rw [abs_of_pos h'] at ha
    rw [ite_eq_left (by linarith [(abs_lt.mp h).2] : 0 < b), ite_eq_left h']

private def edge (p q : ℝ × ℝ) := side p.2 * (side q.1 - side p.1)

private theorem cell (p q r s : ℝ × ℝ) (d : ℝ) (h : d ≤ ‖p‖)
    (hq : dist p q < d) (hr : dist p r < d) (hs : dist p s < d) :
    edge r s - edge p q = edge q s - edge p r := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at h
  simp only [Prod.dist_eq, Real.dist_eq, max_lt_iff] at hq hr hs
  unfold edge
  rcases le_max_iff.mp h with h|h
  · rw [side_eq h hq.1, side_eq h hr.1, side_eq h hs.1]
    ring
  · rw [side_eq h hq.2, side_eq h hr.2]
    ring

private theorem grid (N : ℕ) (u : ℕ → ℕ → ℝ × ℝ)
    (left : ∀ i ≤ N, (u 0 i).1 = -1) (right : ∀ i ≤ N, (u N i).1 = 1)
    (bottom : ∀ i ≤ N, (u i 0).2 = -1) (top : ∀ i ≤ N, (u i N).2 = 1)
    (local_eq : ∀ i < N, ∀ j < N,
      edge (u i (j+1)) (u (i+1) (j+1)) - edge (u i j) (u (i+1) j) =
      edge (u (i+1) j) (u (i+1) (j+1)) - edge (u i j) (u i (j+1))) : False := by
  let hor (j : ℕ) := ∑ i ∈ range N, edge (u i j) (u (i+1) j)
  have he (j) (hj : j < N) : hor (j+1) - hor j = 0 := by
    unfold hor
    rw [← sum_sub_distrib]
    refine (sum_congr rfl fun i hi => local_eq i (mem_range.mp hi) j hj).trans ?_
    rw [sum_range_sub (fun i => edge (u i j) (u i (j+1)))]
    simp [edge, left j hj.le, right j hj.le, left (j+1) hj, right (j+1) hj]
  have hz : hor N - hor 0 = 0 := by
    rw [← sum_range_sub hor]
    exact sum_eq_zero fun j hj => he j (mem_range.mp hj)
  have hb : hor 0 = 0 := by
    apply sum_eq_zero
    intro i hi
    simp [edge, side, bottom i (mem_range.mp hi).le]
  have ht : hor N = 1 := by
    unfold hor
    trans ∑ i ∈ range N, (side (u (i+1) N).1 - side (u i N).1)
    · apply sum_congr rfl
      intro i hi
      simp [edge, side, top i (mem_range.mp hi).le]
    rw [sum_range_sub (fun i => side (u i N).1), left N le_rfl, right N le_rfl]
    norm_num [side]
  linarith

theorem miranda {G : ℝ × ℝ → ℝ × ℝ} (hc : ContinuousOn G square) (hf : Faces G) :
    ∃ p ∈ square, G p = 0 := by
  by_contra! h
  obtain ⟨p,hp,hm⟩ := square_compact.exists_isMinOn
    (show square.Nonempty from ⟨(0,0),by norm_num [square]⟩) hc.norm
  have hd := norm_pos_iff.mpr (h p hp)
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp
    (square_compact.uniformContinuousOn_of_continuous hc) _ hd
  obtain ⟨N,hN⟩ := exists_nat_gt (2 / δ)
  have hn : (0 : ℝ) < N := lt_trans (by positivity) hN
  let x (i : ℕ) := -1 + 2 * (i : ℝ) / N
  have x0 : x 0 = -1 := by simp [x]
  have xN : x N = 1 := by unfold x; field_simp; ring
  have hx (i) (hi : i ≤ N) : x i ∈ Set.Icc (-1 : ℝ) 1 := by
    have hu' : (i : ℝ) ≤ N := by exact_mod_cast hi
    unfold x
    constructor
    · exact le_add_of_nonneg_right (by positivity)
    · rw [← le_sub_iff_add_le', div_le_iff₀ hn]
      linarith
  have hs (i : ℕ) : dist (x i) (x (i+1)) < δ := by
    rw [Real.dist_eq]
    have eq : x i - x (i+1) = -(2 / (N : ℝ)) := by
      unfold x
      push_cast
      ring
    rw [eq, abs_neg, abs_of_pos (by positivity), div_lt_iff₀ hn]
    linarith [(div_lt_iff₀ hδ).mp hN]
  have mem (i j) (hi : i ≤ N) (hj : j ≤ N) : (x i, x j) ∈ square := ⟨hx i hi,hx j hj⟩
  apply grid N (fun i j => G (x i,x j))
  · intro j hj
    exact ((hf _ (mem 0 j (Nat.zero_le _) hj)).1 (by simp [x0])).trans x0
  · intro j hj
    exact ((hf _ (mem N j le_rfl hj)).1 (by simp [xN])).trans xN
  · intro i hi
    exact ((hf _ (mem i 0 hi (Nat.zero_le _))).2 (by simp [x0])).trans x0
  · intro i hi
    exact ((hf _ (mem i N hi le_rfl)).2 (by simp [xN])).trans xN
  intro i hi j hj
  apply cell _ _ _ _ _ (hm (mem i j hi.le hj.le))
  · exact hu _ (mem i j hi.le hj.le) _ (mem (i+1) j hi hj.le)
      (by simp [Prod.dist_eq,hs])
  · exact hu _ (mem i j hi.le hj.le) _ (mem i (j+1) hi.le hj)
      (by simp [Prod.dist_eq,hs])
  · exact hu _ (mem i j hi.le hj.le) _ (mem (i+1) (j+1) hi hj)
      (by simp [Prod.dist_eq,max_lt_iff,hs])

end Orlicz.Counter
