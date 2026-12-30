import Orlicz.CounterAngular
import Orlicz.CounterShooting
import Orlicz.CounterOscillation

/-! # The four boundary faces and the auxiliary iteration -/

noncomputable section
open Set Filter Topology
open Orlicz.Counter.Time
namespace Orlicz.Counter

set_option maxHeartbeats 600000
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def tube (G : ℝ × ℝ → V → Prop) (a r : ℝ) (m : ℕ) : Set (Coordinates V) :=
  {s | s.1.1 ∈ Ioc 0 r ∧ |s.1.2 - gamma a s.1.1| ≤ ell s.1.1 ∧
    |s.2.1| ≤ err (m+2) s.1.1 ∧ ‖s.2.2‖ ≤ err (m+2) s.1.1 ∧ G s.1 s.2.2}

def initial (a r : ℝ) (m : ℕ) (q : ℝ × ℝ) : Coordinates V :=
  ((r,gamma a r + ell r*q.1),err (m+2) r*q.2,0)

def normalize (a : ℝ) (m : ℕ) (s : Coordinates V) : ℝ × ℝ :=
  ((s.1.2 - gamma a s.1.1) / ell s.1.1, s.2.1 / err (m+2) s.1.1)

def replaceP (a : ℝ) (p : ℝ × ℝ) :=
  (p.1,gamma a p.1 + ell p.1 * clip ((p.2 - gamma a p.1) / ell p.1))

def adjust (P : ℝ × ℝ → V →L[ℝ] V) (a : ℝ) (m : ℕ) (s : Coordinates V) :
    Coordinates V :=
  (replaceP a s.1, err (m+2) s.1.1 * clip (s.2.1 / err (m+2) s.1.1),
    P (replaceP a s.1) s.2.2)

variable {a T C D r : ℝ} {m : ℕ} {G : ℝ × ℝ → V → Prop}
    {P : ℝ × ℝ → V →L[ℝ] V} {s : Coordinates V}

theorem face_fixed {x y b d : ℝ} (hb : 0 < b) (hd : 0 < d) (hx : |x / b| = 1)
    (hy : |x| = b → d*b < x*y) : clip (y/d) = x/b := by
  rw [abs_div,abs_of_pos hb,div_eq_iff hb.ne',one_mul] at hx
  have hh := hy hx
  rcases (abs_eq hb.le).mp hx with h|h
  · rw [h] at hh ⊢
    rw [div_self hb.ne',clip,min_eq_left ((le_div_iff₀ hd).mpr (by nlinarith)),
      max_eq_right (by norm_num)]
  · rw [h] at hh ⊢
    rw [neg_div,div_self hb.ne',clip,max_eq_left
      ((min_le_right _ _).trans ((div_le_iff₀ hd).mpr (by nlinarith)))]

theorem scaled_mem {x y : ℝ} (hx : 0 < x) (hy : y ∈ Icc (-1:ℝ) 1) :
    |x*y| ≤ x := by
  rw [abs_mul,abs_of_pos hx]
  exact mul_le_of_le_one_right hx.le (abs_le.mpr hy)

omit [NormedSpace ℝ V] in
theorem initial_mem (hr : 0 < r) (hg : ∀ p, G p 0) :
    MapsTo (initial a r m) square (tube G a r m) := by
  intro q hq
  refine ⟨⟨hr,le_rfl⟩,?_,scaled_mem (err_pos _ hr) hq.2,?_,hg _⟩
  · simp only [initial,add_sub_cancel_left]
    exact scaled_mem (ell_pos _) hq.1
  · simpa only [initial,norm_zero] using (err_pos (m+2) hr).le

omit [NormedSpace ℝ V] in
theorem normalize_initial (hr : 0 < r) (a : ℝ) (m : ℕ) (q : ℝ × ℝ) :
    normalize a m (initial a r m q : Coordinates V) = q := by
  simp [normalize,initial,(ell_pos r).ne',(err_pos (m+2) hr).ne']

theorem normalize_adjust (P : ℝ × ℝ → V →L[ℝ] V) (a : ℝ) (m : ℕ)
    (hs : 0 < s.1.1) : normalize a m (adjust P a m s) = cut (normalize a m s) := by
  simp [normalize,adjust,replaceP,cut,(ell_pos s.1.1).ne',(err_pos (m+2) hs).ne']

theorem adjust_same (hs : 0 < s.1.1) (hq : normalize a m s ∈ square)
    (hw : P s.1 s.2.2 = s.2.2) : adjust P a m s = s := by
  have hq₁ := clip_fixed hq.1
  have hq₂ := clip_fixed hq.2
  simp only [normalize] at hq₁ hq₂
  have h₁ : replaceP a s.1 = s.1 := by
    rw [replaceP,hq₁,mul_div_cancel₀ _ (ell_pos s.1.1).ne',add_sub_cancel]
  rw [adjust,h₁,hw,hq₂,mul_div_cancel₀ _ (err_pos (m+2) hs).ne']

omit [NormedSpace ℝ V] in
theorem normalize_cont (a : ℝ) (m : ℕ) (hs : 0 < s.1.1) :
    ContinuousAt (normalize (V := V) a m) s := by
  have hx : ContinuousAt (fun t : Coordinates V => t.1.1) s := by fun_prop
  have hg := (gamma_deriv a hs).continuousAt.comp (f := fun t : Coordinates V => t.1.1) hx
  have he := (ell_deriv hs).continuousAt.comp (f := fun t : Coordinates V => t.1.1) hx
  have hh : ContinuousAt (err (m+2)) s.1.1 :=
    (eta_deriv hs).continuousAt.mul ((continuousAt_id.inv₀ hs.ne').pow _)
  exact (((continuousAt_snd.comp continuousAt_fst).sub hg).div he (ell_pos _).ne').prodMk_nhds
    ((continuousAt_fst.comp continuousAt_snd).div (hh.comp (f := fun t : Coordinates V => t.1.1) hx) (err_pos (m+2) hs).ne')

theorem adjust_cont (hs : 0 < s.1.1) (hc : ContinuousAt P (replaceP a s.1)) (m : ℕ) :
    ContinuousAt (adjust P a m) s := by
  have hx : ContinuousAt (fun t : Coordinates V => t.1.1) s := by fun_prop
  have hg := (gamma_deriv a hs).continuousAt.comp (f := fun t : Coordinates V => t.1.1) hx
  have he := (ell_deriv hs).continuousAt.comp (f := fun t : Coordinates V => t.1.1) hx
  have hh : ContinuousAt (err (m+2)) s.1.1 :=
    (eta_deriv hs).continuousAt.mul ((continuousAt_id.inv₀ hs.ne').pow _)
  have hn := normalize_cont a m hs
  have hp : ContinuousAt (fun t : Coordinates V => replaceP a t.1) s :=
    hx.prodMk_nhds (hg.add (he.mul (clip_continuous.continuousAt.comp hn.fst)))
  exact hp.prodMk_nhds (((hh.comp (f := fun t : Coordinates V => t.1.1) hx).mul
    (clip_continuous.continuousAt.comp hn.snd)).prodMk_nhds
    ((hc.comp (f := fun t : Coordinates V => replaceP a t.1) hp).clm_apply (continuousAt_snd.comp continuousAt_snd)))

end Orlicz.Counter
