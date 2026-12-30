import Orlicz.CounterSolution
import Orlicz.CounterReturn
import Orlicz.CounterGeometric
import Orlicz.CounterCapsEnergy

/-! # The prescribed initial embedding

The shooting argument determines a single initial support. For any global
geometric solution starting at the same embedding, its support satisfies
the scalar equation, including at the initial time. Thus the comparison on
successive time intervals applies to every such solution.
-/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
namespace Orlicz.Counter

theorem construction {α : ℝ≥0} (hα : 0 < α) (hα₁ : α < 1) (maps : Time.TimeMaps α) :
    ∃ (ε a : ℝ) (F : ℝ → Pair) (M : Surface 2) (X : Path 2),
      0 < ε ∧ a < Real.pi / 2 ∧ Example ε a F M X := by
  obtain ⟨ε,a,T,D,r,m,F,G,step,hε,hpos,ha,ha',hr,hF,A,B,J,he⟩ :=
    Time.shoot hα hα₁ maps
  obtain ⟨M,X,E⟩ := solution hα hα₁ hε ha ha' hr hF A B J he
  exact ⟨ε,a,F,M,X,hpos,ha',E⟩

variable {ε a : ℝ} {F : ℝ → Pair} {M : Surface 2} {X : Path 2}

theorem Example.prescribed (E : Example ε a F M X) :
    ∃ (Z : C(Directions 2,Ambient 2)) (ν : Directions 2 → Directions 2),
      InitialEmbedding M Z ν ∧ X.StartsAt (f ε) (speed F) Z ν ∧
      ∀ Y : Path 2, Y.Local → Y.D = Ici 0 → Y.StartsAt (f ε) (speed F) Z ν →
        ¬ ∃ L, SmoothLimit atTop Y.M L := by
  obtain ⟨W⟩ := E.embedding
  have I : InitialEmbedding M (W.x 0) (W.ν 0) :=
    ⟨W.outward 0 le_rfl,(W.embedded 0 le_rfl).injective,W.immersed 0 le_rfl,
      (W.support 0 le_rfl).trans (congrArg Surface.h E.initial)⟩
  refine ⟨_,_,I,⟨W,rfl,rfl⟩,?_⟩
  rintro Y hn hd ⟨V,hZ,_⟩
  have hi : Y.h 0 = M.h := by rw [← V.support 0 le_rfl,hZ,I.support]
  obtain ⟨hS,hE⟩ := geometric_scalar hd hn V
  exact E.obstruction Y hi hn hd hS hE

theorem Example.no_gradient_inequality (E : Example ε a F M X) :
    ¬ Path.GradientInequality (dataMeasure (f ε)) (f ε) (speed F) (fromOne (speed F)) := by
  intro J
  obtain ⟨Z,ν,I,_,h⟩ := E.prescribed
  obtain ⟨Y,_,hn,hd,hY,L,_,hL⟩ := theorem_2_3_geometric_of_gradient (by decide : 0 < 2)
    (f_smooth E.small) (f_pos E.small) (speed_smooth E.perturbation)
    (separated E.small F) M I J
  exact h Y hn hd hY ⟨L,hL⟩

end Orlicz.Counter
