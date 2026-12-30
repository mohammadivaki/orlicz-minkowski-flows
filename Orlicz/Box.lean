import Orlicz.Geometry

/-! # The width and volume of a convex body -/

noncomputable section
open Set MeasureTheory ConvexBody
open scoped RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace Orlicz
variable {n : ℕ}

/-- Reflect v onto the first coordinate vector. The first interval has
length equal to the width in direction v. The other n intervals lie in
[−b,b] by the support bound. -/
theorem box (K : Body n) {b : ℝ} (hb : 0 < b) (hu : ∀ u, supp K u ≤ b)
    (v : Directions n) : vol K ≤ width K v * (2*b)^n := by
  let e : Ambient n := EuclideanSpace.single 0 1
  let Φ : Ambient n ≃ₗᵢ[ℝ] Ambient n := (ℝ ∙ (v.val - e))ᗮ.reflection
  have he : Φ v.val = e := Submodule.reflection_sub (by simp [e])
  have hi (x : Ambient n) : Φ x 0 = ⟪x,v.val⟫ := by
    rw [← Φ.inner_map_map x v.val, he]
    simp [e]
  let Ψ : Ambient n → Fin (n+1) → ℝ := fun x => (Φ x).ofLp
  have hp : MeasurePreserving Ψ volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp _).comp Φ.measurePreserving
  let l := fun i : Fin (n+1) => if i = 0 then -supp K (opposite v) else -b
  let u := fun i : Fin (n+1) => if i = 0 then supp K v else b
  have hs : (K : Set (Ambient n)) ⊆ Ψ ⁻¹' Icc l u := by
    intro x hx
    have hc (i : Fin (n+1)) : l i ≤ Ψ x i ∧ Ψ x i ≤ u i := by
      by_cases h : i = 0
      · subst i
        simp only [l,u,ite_true,Ψ,hi]
        refine ⟨neg_le.mp ?_,inner_le_innerSupportFun _ hx⟩
        simpa [opposite,supp] using inner_le_innerSupportFun (opposite v).val hx
      · simp only [l,u,h,↓reduceIte,Ψ]
        have := (PiLp.norm_apply_le (Φ x) i).trans
          ((Φ.norm_map x).le.trans (norm_le_of_supp_le hb.le hu x hx))
        exact abs_le.mp this
    exact ⟨fun i => (hc i).1,fun i => (hc i).2⟩
  have hlu : l ≤ u := by
    obtain ⟨x,hx⟩ := K.nonempty
    exact (hs hx).1.trans (hs hx).2
  have hm := (measure_mono (μ:=volume) hs).trans_eq
    (hp.measure_preimage measurableSet_Icc.nullMeasurableSet)
  apply (ENNReal.toReal_mono isCompact_Icc.measure_ne_top hm).trans
  rw [Real.volume_Icc_pi_toReal hlu, Fin.prod_univ_succ]
  simp [u,l,width,sub_neg_eq_add,two_mul]

end Orlicz
