import Orlicz.CounterRegion

/-! # Bounds for the time map on the shrinking region -/

noncomputable section
open Set Filter Topology
open Orlicz.Counter.Time
namespace Orlicz.Counter

set_option maxHeartbeats 600000
variable {V : Type*} [NormedAddCommGroup V]
variable {a T C D r : ℝ} {m N : ℕ} {G : ℝ × ℝ → V → Prop}
    {s t : Coordinates V}

structure Passage (a T : ℝ) (m : ℕ) (s t : Coordinates V) : Prop where
  lower : -2*T*eta s.1.1 ≤ t.1.1-s.1.1
  upper : t.1.1-s.1.1 ≤ -T*eta s.1.1/2
  positive : 0 < t.1.1
  decreases : t.1.1 < s.1.1
  stable : ‖t.2.2‖ ≤ err (m+2) t.1.1 / 2
  unstable : |s.2.1| = err (m+2) s.1.1 → err (m+2) t.1.1 * err (m+2) s.1.1 < s.2.1*t.2.1
  angular : |s.1.2 - gamma a s.1.1| = ell s.1.1 →
    ell t.1.1 * ell s.1.1 < (s.1.2 - gamma a s.1.1)*(t.1.2 - gamma a t.1.1)

theorem beta_step {β β' E E' l : ℝ} (h : 4 ≤ l) (hp : 0 < E) (he : E' ≤ 2*E)
    (hh : |β' - l*β| ≤ E/8) (hb : |β| = E) : E'*E < β*β' := by
  rcases (abs_eq hp.le).mp hb with h'|h' <;> rw [h'] at hh ⊢
  · have hh' := (abs_le.mp hh).1
    rw [mul_comm E β']
    exact mul_lt_mul_of_pos_right (by nlinarith) hp
  · have hh' := (abs_le.mp hh).2
    rw [neg_mul,mul_comm E β',← neg_mul]
    exact mul_lt_mul_of_pos_right (by nlinarith) hp

def Transverse (a C : ℝ) (N : ℕ) (p : ℝ × ℝ) (u : Pair) : Prop :=
  let z := p.2 - gamma a p.1
  |u 0 + eta p.1| ≤ C * eta p.1 * (p.1⁻¹)^6 * |z| ∧
  z*(u 1 - deriv (gamma a) p.1 * u 0) ≥
    -C*eta p.1*(p.1⁻¹)^3*z^2 - C*eta p.1*(p.1⁻¹)^N*|z| ^3

theorem passage (ht : 0 < T) (hg : 4 ≤ Real.exp (2*T)) (a C D : ℝ) (m N : ℕ) :
    ∀ᶠ x in 𝓝[>] (0:ℝ), ∀ (s t : Coordinates V) (u : Pair), s.1.1 = x →
      |s.1.2 - gamma a x| ≤ ell x → ‖s.2.2‖ ≤ err (m+2) x →
      Transverse a C N s.1 u →
      Estimates s.1 s.2.1 s.2.2 u T D (err m x) (err (m+2) x) t → Passage a T m s t := by
  filter_upwards [self_mem_nhdsWithin, radial_step ht C D m, angular_step ht a C D m N,
    eventual_size D m, err_upper (m+2) ht,eventually_err (1024*T) 5 zero_lt_one,
    eventually_err (4*T) 1 zero_lt_one] with x hx hr ha hd hu hs hm
  intro s t u h hz hw ht' he
  subst x
  obtain ⟨hl,hh⟩ := hr _ _ _ hz ht'.1 he.first
  obtain ⟨hp,hq,hη,_⟩ := shrink hx ht hs.le hm.le hl hh
  have hp' : 0 < t.1.1 := (half_pos (show 0 < s.1.1 from hx)).trans_le hp
  refine ⟨hl,hh,hp',hq,?_,beta_step hg (err_pos _ hx) (hu _ hp hq hl)
    (he.unstable.trans hd),fun h => ha _ _ _ _ _ h ht'.2 hl hh he.first ?_⟩
  · linarith [err_lower (m+2) hp' hq.le hη,he.stable]
  · rw [add_sub_cancel]
    exact he.second

end Orlicz.Counter
