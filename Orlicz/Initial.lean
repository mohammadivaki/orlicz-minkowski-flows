import Orlicz.FirstVariation
import Orlicz.Barriers
import Orlicz.ApproxDensity
import Orlicz.ApproxLaw
noncomputable section
open Set Filter Topology MeasureTheory ConvexBody
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
namespace Orlicz
variable {n : ℕ}
variable {ϕ Φ : ℝ → ℝ} {μ : Measure (Directions n)} {f : Profile n}


theorem sphere_support (u : Directions n) : supp (closedUnitBall (Ambient n)) u = 1 := by
  change (closedUnitBall (Ambient n)).innerSupportFun u.val = 1
  rw [innerSupportFun_closedUnitBall, norm_dir]

def sphere (n : ℕ) : Surface n where
  K := closedUnitBall (Ambient n)
  origin := by
    change (0 : Ambient n) ∈ interior (Metric.closedBall 0 1)
    exact interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball (Metric.mem_ball_self zero_lt_one)
  smooth := by
    intro x hx
    rw [show (closedUnitBall (Ambient n)).innerSupportFun = fun x => ‖x‖ by ext; simp [innerSupportFun_closedUnitBall]]
    exact (contDiffAt_norm ℝ hx).contDiffWithinAt
  pos := fun u => (sphere_support u).symm ▸ zero_lt_one
  radii := fun _ _ => 1
  principal := by
    intro u
    rw [show ⇑(supp (closedUnitBall (Ambient n))) = fun _ => 1 from funext sphere_support]
    exact principal_constant u zero_lt_one
  curvature := 1
  density := by intro u; simp [pk_const]

abbrev unitVolume (n : ℕ) := vol (sphere n).K
theorem unitVolume_pos (n : ℕ) : 0 < unitVolume n := volume_positive _

theorem sphere_inv (G : Symmetry n) : Invariant G (sphere n).h :=
  fun _ _ _ => (sphere_support _).trans (sphere_support _).symm

theorem sphere_entropy (μ : Measure (Directions n)) (Φ : ℝ → ℝ) :
    entropy μ Φ (sphere n) = μ.real univ * Φ 1 := by
  have he (u) : (sphere n).h u = 1 := sphere_support u
  simp [entropy,he,integral_const,smul_eq_mul]

theorem Approx.Law.primitive_eq (A : Approx.Law ϕ) :
    Primitive ϕ (Approx.primitive ϕ) 1 :=
  fun _ hz => by rw [one_mul]; exact A.deriv hz

/-- The input consists of the smooth support equation and its principal frame.
The volume and entropy variations are derived in FirstVariation. -/
structure Path.Evolution (X : Path n) (f : Profile n) (ϕ : ℝ → ℝ) where
  smooth : X.SmoothTime
  equation : ∀ t ∈ X.D, ∀ u, HasDerivWithinAt (fun z => X.h z u) (X.v f ϕ t u) X.D t
  frame : Regularity.Flow n X.height X.det X.rate X.r (fun x => f x.2) ϕ
  initial : ∀ x ∈ frame.init, x.1.val = 0

def Path.Evolution.motion {X : Path n} [IsFiniteMeasure μ] {s : ℝ}
    (H : X.Evolution f ϕ) (d : Datum f μ) (P : Speed ϕ) (Q : Primitive ϕ Φ s) :
    X.Motion μ f ϕ Φ s :=
  ⟨H.equation,volume_derivative H.frame.hn d H.smooth H.equation,
    entropy_derivative_smooth H.smooth P Q H.equation, H.frame,H.initial⟩

theorem Datum.spanning (d : Datum f μ) : Spanning μ := by
  let _ := d.openPos
  intro v
  apply (isOpen_lt continuous_const (hat v).continuous).measure_pos μ
  exact ⟨v, by simp [hat]⟩

theorem even_iff {h : Directions n → ℝ} : Invariant {opposite} h ↔ ∀ u, h (opposite u) = h u :=
  ⟨fun h => h _ (mem_singleton _),fun h _ h' => (mem_singleton_iff.mp h').symm ▸ h⟩

theorem Path.Cluster.zeta_eq [IsFiniteMeasure μ] {X : Path n} {M : Surface n} {γ : ℝ}
    (h : X.Cluster f ϕ M γ) (d : Datum f μ) (P : Speed ϕ) :
    γ = zeta μ ϕ M := by
  let _ := d.openPos
  exact (eq_div_iff (moment_pos (μ := μ) P M).ne').mpr (h.2.1.weak d P).balance.symm

theorem Path.Cluster.size {X : Path n} {M : Surface n} {γ a b w v : ℝ} {G : Symmetry n}
    (h : X.Cluster f ϕ M γ) (hs : ∀ t ∈ X.D, Size G a b w v (X.M t).K) :
    Size G a b w v M.K := by
  obtain ⟨t,_,ht,hk,_⟩ := h.2.2
  exact size_limit hk.2.1 (Eventually.of_forall fun i => hs _ (ht i))

theorem Path.Cluster.multiplier {X : Path n} {M : Surface n} {γ l L : ℝ}
    (h : X.Cluster f ϕ M γ) (hs : ∀ t ∈ X.D, X.η t ∈ Icc l L) : γ ∈ Icc l L := by
  obtain ⟨t,_,ht,_,he⟩ := h.2.2
  exact isClosed_Icc.mem_of_tendsto he (Eventually.of_forall fun i => hs _ (ht i))

theorem bound_width {K : Body n} {b v : ℝ} (hb : 0 < b) (hu : ∀ u, supp K u ≤ b)
    (hv : v ≤ vol K) (u : Directions n) : v / (2*b)^n ≤ width K u :=
  (div_le_iff₀ (by positivity : 0 < (2*b)^n)).mpr (hv.trans (box K hb hu u))

theorem ratio_bounds {K : Body n} {b v l L : ℝ} (hb : 0 < b) (hv : 0 < v) (hl : 0 < l)
    (hu : ∀ u, supp K u ≤ b) (hvol : v ≤ vol K) {m γ : ℝ} (hm : m ∈ Icc l L)
    (he : γ = ((n:ℝ)+1) * vol K / m) :
    γ ∈ Icc (((n:ℝ)+1)*v / L) (((n:ℝ)+1)*(2*b)^(n+1) / l) := by
  rw [he]
  have hp := hv.trans_le hvol
  exact ⟨div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hvol (by positivity))
      (hl.trans_le hm.1) hm.2, div_le_div₀ (by positivity)
    (mul_le_mul_of_nonneg_left (vol_upper hb hu) (by positivity)) hl hm.1⟩
end Orlicz
