import Orlicz.CounterCapsExtension
import Orlicz.CounterCapsRepresentation
import Orlicz.CounterCapsSpeed

/-! # The cap kernels and their determinant in Lemma 2.1

The circular average admits a smooth extension through any prescribed
finite order across t = 0. The value on the half-space t ≥ 0 is independent
of the order of the extension. -/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace Orlicz.Counter

set_option maxHeartbeats 600000
set_option synthInstance.maxSize 1024

namespace Radial

def average (m : Weight) (q : Domain) :=
  ∫ u : Directions 1, m (q.1,q.2 • u.val) ∂area 1

theorem average_smooth {m : Weight} (hm : ContDiff ℝ ∞ m) : ContDiff ℝ ∞ (average m) := by
  let G := fun z : Domain × Plane => m (z.1.1,z.1.2 • z.2)
  have hc : ContDiff ℝ ∞ G :=
    hm.comp (contDiff_fst.fst.prodMk (contDiff_fst.snd.smul contDiff_snd))
  have h := TauCeti.contDiffOn_integral_smul_of_contDiffOn
    (μ := area 1) (ι := fun y : Directions 1 => y.val) (U := univ)
    (integrable_const (1 : ℝ)) continuous_subtypeVal isOpen_univ
    hc.contDiffOn (fun _ _ _ => mem_univ _)
  simpa only [one_smul, contDiffOn_univ] using! h

theorem average_even (m : Weight) : Even (average m) := by
  intro p r
  let Q := LinearIsometryEquiv.neg ℝ (E := Plane)
  have h := (Newton.sphereIso_preserving Q).integral_comp (Newton.sphereIso Q).measurableEmbedding
    (fun u => m (p,r • u.val))
  change (∫ u : Directions 1, m (p,r • -u.val) ∂area 1) = _ at h
  simpa only [average,neg_smul,smul_neg] using h

end Radial

def Extends (K : CapKernel) :=
  ∀ j : ℕ, ∃ E : CapKernel, ContDiff ℝ j E ∧
    ∀ x y t : ℝ, 0 ≤ t → E (x,y,t) = K (x,y,t)

theorem row_extends {m n : Weight} (hm : ContDiff ℝ ∞ m) (hn : ContDiff ℝ ∞ n) :
    Extends (row m n) := by
  intro j
  obtain ⟨g,hg,h₀⟩ := Radial.extension (Radial.average_smooth hm) (Radial.average_even m) j
  obtain ⟨k,hk,h₁⟩ := Radial.extension (Radial.average_smooth hn) (Radial.average_even n) j
  let reindex := fun q : ℝ × ℝ × ℝ => ((q.1,q.2.1),q.2.2)
  have hr : ContDiff ℝ j reindex := by unfold reindex; fun_prop
  refine ⟨fun q => ![g (reindex q), k (reindex q)],contDiff_pi.mpr fun i => ?_,
    fun x y t ht => ?_⟩
  · fin_cases i
    · exact hg.comp hr
    · exact hk.comp hr
  · change ![g ((x,y),t), k ((x,y),t)] = _
    rw [h₀ _ ht,h₁ _ ht]
    rfl

/-- The kernel identity is valid simultaneously for all continuous perturbations
vanishing on the negative half-line. The determinant is nonzero for positive ε. -/
theorem kernels {ε : ℝ} (hε : Small ε) (hpos : 0 < ε) :
    ∃ K : CapKernel, Extends K ∧
      (∀ᶠ p in 𝓝 (0 : Param), K (p.1,p.2,0) = diagonal ε p) ∧
      (∀ᶠ p in 𝓝 (0 : Param), K (p.1,p.2,0) 0 * deriv (fun y => K (p.1,y,0) 1) p.2 -
        K (p.1,p.2,0) 1 * deriv (fun y => K (p.1,y,0) 0) p.2 ≠ 0) ∧
      Represents ε K := by
  obtain ⟨m,n,hm,hn,hr,hd⟩ := representation hε
  exact ⟨_,row_extends hm hn,hd,determinant_ne hpos hd,hr⟩

end Orlicz.Counter
