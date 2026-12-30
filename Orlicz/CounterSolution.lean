import Orlicz.CounterBridge
import Orlicz.CounterArc

/-! # The single initial hypersurface chosen by the shooting argument -/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace NNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical ChristoffelMinkowski.Short
open ParabolicCurvature.Analysis
namespace Orlicz.Counter

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000

attribute [local instance] derivativesGroup derivativesSpace bilinearGroup bilinearSpace
  dualGroup dualSpace derivativesFinite

variable {α : ℝ≥0} {ε a T D r : ℝ} {m : ℕ} {F : ℝ → Pair} {G : Point 2 → ℝ}
  {step : Time.State α → Time.State α}

structure Example (ε a : ℝ) (F : ℝ → Pair) (M : Surface 2) (X : Path 2) : Prop where
  small : Small ε
  perturbation : Perturbation F
  shape : ∃ x y β : ℝ, 0 < x ∧ x < R ∧ |β| < 1/2 ∧ M.h = (1+β) • Hp ε x y
  initial : X.M 0 = M
  local_eq : X.Local
  global : X.D = Ici 0
  scalar : Nonempty (X.Evolution (f ε) (speed F))
  embedding : Nonempty (X.GeometricFlow (f ε) (speed F))
  arc : LimitArc X (f ε) (speed F) ε a
  obstruction : ∀ Y : Path 2, Y.h 0 = M.h → Y.Local → Y.D = Ici 0 → Y.SmoothTime →
    (∀ t ∈ Y.D, ∀ u, HasDerivWithinAt (fun z => Y.h z u)
      (Y.v (f ε) (speed F) t u) Y.D t) → ¬ ∃ L, SmoothLimit atTop Y.M L

theorem solution (hα : 0 < α) (hα₁ : α < 1) (hε : Small ε) (ha : 0 < a) (ha' : a < Real.pi/2)
    (hr : r < R) (hF : Perturbation F) (A : Scalar.Operator (f ε) (speed F) G)
    (B : Time.TimeMap ε a T D m F G step r)
    (J : ReturnMap (Time.Chart.P α ε) (Time.admissible ε) step a T r m)
    (he : ∀ x ∈ Ioc 0 r, err (m+2) x < 1/2) :
    ∃ (M : Surface 2) (X : Path 2), Example ε a F M X := by
  obtain ⟨c,hw,hc,hs,hx⟩ := J.orbit
  obtain ⟨M,hM,hm⟩ := Time.initial_surface hα hα₁ J.time hw (B.segment _ (hc 0))
  have h₀ := hc 0
  have hp := f_pos hε
  have hf := f_smooth hε
  have hϕ := speed_smooth hF
  let _ := data_finite hp
  have d : Datum (f ε) (dataMeasure (f ε)) := ⟨hf,hp,rfl⟩
  have hn : 0 < 2 := by decide
  obtain ⟨X,hX,hN,⟨H⟩,C⟩ := local_flow hn M hf hp hϕ
  have V := H.motion d hϕ hϕ.primitive_one
  have hB := V.local_control hN ((separated hε F).separation hp)
  obtain ⟨hd,hk⟩ := V.continue_flow C hB
  have hstart : X.h 0 = Time.support ε (c 0) := by rw [Path.h,hX,hM]
  have hv := Time.orbit_tracks A B hc hs hx hd hN H.smooth H.equation hstart
  refine ⟨M,X,hε,hF,⟨_,_,_,h₀.1.1,h₀.1.2.trans_lt hr,h₀.2.2.1.trans_lt (he _ h₀.1),hm⟩,
    hX,hN,hd,⟨H⟩,X.geometric_flow hd H.smooth H.equation hf hp hϕ hn,
    hv.arc ha ha' hε hF hN hd hk,?_⟩
  intro Y hi hY hd' hS hE
  exact (Time.orbit_tracks A B hc hs hx hd' hY hS hE (hi.trans hM)).no_limit ha ha'

end Orlicz.Counter
