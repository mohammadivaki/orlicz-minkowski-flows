import Orlicz.CounterMiranda

/-! # Selection of one initial condition for all iterates -/

noncomputable section
open Set Filter Topology
namespace Orlicz.Counter

def clip (s : ℝ) : ℝ := max (-1) (min 1 s)

theorem clip_mem (s : ℝ) : clip s ∈ Icc (-1 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem clip_fixed {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) : clip s = s := by
  rw [clip, min_eq_right hs.2, max_eq_right hs.1]

theorem clip_face {s : ℝ} (hs : s ∉ Icc (-1 : ℝ) 1) : |clip s| = 1 := by
  rcases not_and_or.mp hs with h|h
  · rw [clip, max_eq_left ((min_le_right _ _).trans (lt_of_not_ge h).le)]
    simp
  · rw [clip,min_eq_left (lt_of_not_ge h).le, max_eq_right (by norm_num)]
    simp

theorem clip_continuous : Continuous clip :=
  continuous_const.max (continuous_const.min continuous_id)

def cut (q : ℝ × ℝ) := (clip q.1,clip q.2)

/-- The two normalized coordinates of the auxiliary step. The remaining
coordinates may live in an infinite dimensional function space. -/
structure Shooting {X : Type*} [TopologicalSpace X] (D : Set X)
    (start : ℝ × ℝ → X) (step : X → X) (point : X → ℝ × ℝ)
    (raw : X → ℝ × ℝ) (aux : X → X) : Prop where
  start_cont : ContinuousOn start square
  start_mem : MapsTo start square D
  start_point : ∀ q ∈ square, point (start q) = q
  raw_cont : ContinuousOn raw D
  point_cont : ContinuousOn point D
  aux_cont : ContinuousOn aux D
  aux_mem : MapsTo aux D D
  projected : ∀ u ∈ D, point (aux u) = cut (raw u)
  same : ∀ u ∈ D, raw u ∈ square → aux u = step u
  left_right : ∀ u ∈ D, |(point u).1| = 1 → (point (aux u)).1 = (point u).1
  top_bottom : ∀ u ∈ D, |(point u).2| = 1 → (point (aux u)).2 = (point u).2

namespace Shooting

variable {X : Type*} [TopologicalSpace X] {D : Set X} {start : ℝ × ℝ → X}
  {step : X → X} {point raw : X → ℝ × ℝ} {aux : X → X}
  (S : Shooting D start step point raw aux)

include S

theorem persistent (u : X) (hu : u ∈ D) (n : ℕ) :
    (|(point u).1| = 1 → (point (aux^[n] u)).1 = (point u).1) ∧
    (|(point u).2| = 1 → (point (aux^[n] u)).2 = (point u).2) := by
  induction n with
  | zero => exact ⟨fun _ => rfl,fun _ => rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have hv := S.aux_mem.iterate n hu
    exact ⟨fun h => (S.left_right _ hv (by rw [ih.1 h,h])).trans (ih.1 h),
      fun h => (S.top_bottom _ hv (by rw [ih.2 h,h])).trans (ih.2 h)⟩

theorem hit (n : ℕ) : ∃ q ∈ square, point (aux^[n] (start q)) = 0 := by
  have hc := (S.point_cont.comp (S.aux_cont.iterate S.aux_mem n)
    (S.aux_mem.iterate n)).comp S.start_cont S.start_mem
  apply miranda hc
  intro q hq
  have h := S.persistent _ (S.start_mem hq) n
  rw [S.start_point q hq] at h
  exact h

theorem no_cut (u : X) (hu : u ∈ D) (n : ℕ) (h : point (aux^[n] (aux u)) = 0) :
    raw u ∈ square := by
  have hface := S.persistent _ (S.aux_mem hu) n
  rw [h,S.projected u hu] at hface
  constructor
  · by_contra h₁
    have e := clip_face (s := (raw u).1) h₁
    have h' : (0 : ℝ) = clip (raw u).1 := hface.1 e
    simp [← h'] at e
  · by_contra h₂
    have e := clip_face (s := (raw u).2) h₂
    have h' : (0 : ℝ) = clip (raw u).2 := hface.2 e
    simp [← h'] at e

/-- The compactness argument is in the two initial coordinates only. -/
theorem select : ∃ q ∈ square, ∀ n : ℕ, step^[n] (start q) ∈ D := by
  let L (i : ℕ) := square ∩ (raw ∘ aux^[i] ∘ start) ⁻¹' square
  have closed (i : ℕ) : IsClosed (L i) :=
    (S.raw_cont.comp ((S.aux_cont.iterate S.aux_mem i).comp S.start_cont S.start_mem)
      ((S.aux_mem.iterate i).comp S.start_mem)).preimage_isClosed_of_isClosed
        square_compact.isClosed square_compact.isClosed
  let K (k : ℕ) := ⋂ i ≤ k, L i
  have dec (k) : K (k+1) ⊆ K k := fun q h =>
    mem_iInter₂.mpr fun i hi => mem_iInter₂.mp h i (by omega)
  have incl (k) : K k ⊆ square := fun q h => (mem_iInter₂.mp h 0 (Nat.zero_le k)).1
  have cl (k) : IsClosed (K k) := isClosed_iInter fun i => isClosed_iInter fun _ => closed i
  have ne (k) : (K k).Nonempty := by
    obtain ⟨q,hq,h⟩ := S.hit (k+1)
    refine ⟨q,mem_iInter₂.mpr fun i hi => ⟨hq,?_⟩⟩
    apply S.no_cut _ (S.aux_mem.iterate i (S.start_mem hq)) (k-i)
    rw [← Function.iterate_succ_apply, ← Function.iterate_add_apply,
      show (k-i).succ+i = k+1 by omega]
    exact h
  obtain ⟨q,hq⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    K dec ne (square_compact.of_isClosed_subset (cl 0) (incl 0)) cl
  have init := S.start_mem (incl 0 (mem_iInter.mp hq 0))
  have same (i : ℕ) : step^[i] (start q) = aux^[i] (start q) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',ih]
      exact (S.same _ (S.aux_mem.iterate i init)
        (mem_iInter₂.mp (mem_iInter.mp hq i) i le_rfl).2).symm
  exact ⟨q,incl 0 (mem_iInter.mp hq 0),fun i => (same i).symm ▸ S.aux_mem.iterate i init⟩

end Shooting
end Orlicz.Counter
