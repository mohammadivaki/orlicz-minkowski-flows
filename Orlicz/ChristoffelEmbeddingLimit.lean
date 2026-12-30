import Orlicz.Christoffel
import Orlicz.LocalCompactJets

/-! # Convergence in all derivatives of the supports in (5.2)

The polar estimates imply uniform bounds for all spatial derivatives
of the original supports. Step 7 determines the pointwise limit.
-/

noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open ParabolicCurvature ParabolicCurvature.Analysis ParabolicCurvature.Evolution

namespace Orlicz.Christoffel

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 850000

variable {n k : ℕ} {a b p t T : ℝ} {F : (Fin n → ℝ) → ℝ}
    {f : Ambient n → ℝ} {P : Point n → ℝ} {u : ℝ → Ambient n → ℝ}

open Polar
open DualSupport (Strict ray)
open Continuation (JetBound tube tube_open tube_sphere directionOf)

namespace PolarFlow

theorem primal_limit {s : Ambient n → ℝ} (B : Bounds (rootDomain n) (Ici 0) u)
    (hs : ∀ t, 0 ≤ t → Strict (u t))
    (hp : ∀ x : Directions n, Tendsto (fun t => DualSupport.dual (u t) x.val) atTop
      (𝓝 (DualSupport.dual s x.val))) :
    Analysis.Converges (fun t => DualSupport.dual (u t)) (DualSupport.dual s) := by
  let q := fun t : Ici (0:ℝ) => u t.val
  have hq (t) : Strict (q t) := hs _ t.prop
  have hj (k : ℕ) : JetBound (Metric.sphere (0 : Ambient n) 1) q k :=
    ⟨fun i x hx => (hq i).smooth ⟨x,hx⟩,fun j _ =>
      ⟨B.C j,fun i x hx => B.derivatives j i.val i.prop x (B.contains hx)⟩⟩
  have hd := Scalar.dual_jets (s:=q) B.compact B.inside (fun i => B.data_mem i.val i.prop) hq hj
  choose C hC using fun m => (hd m).bound m le_rfl
  have hp' (x : Ambient n) (_ : x ∈ tube n) :
      Tendsto (fun t => DualSupport.dual (u t) x) atTop (𝓝 (DualSupport.dual s x)) := by
    rw [DualSupport.radial s x]
    exact (hp (directionOf x)).congr' (Eventually.of_forall fun _ => (DualSupport.radial _ x).symm)
  exact (smooth_limit_of_pointwise (f:=fun t => DualSupport.dual (u t)) (C:=C)
    (tube_open n) (tube_sphere n)
    (fun t ht x hx => ((hd 0).smooth ⟨t,ht⟩ x hx).contDiffWithinAt)
    (fun m t ht => hC m ⟨t,ht⟩) hp').2

/-- Step 7 with smooth convergence of the original supports. -/
theorem steady_with_limit (hn : 0 < n) (H : Assumption51 F) (hf : PositiveSmooth f)
    (hp : (k:ℝ)+1 < p) (E : Speed k p f F P)
    (A : Spheres P a b) (hu : u 0 = (fun _ => a⁻¹))
    (S : Global (speed F k p f) (rootDomain n) u) (B : Bounds (rootDomain n) (Ici 0) u) :
    ∃ g, Steady P (rootDomain n) g ∧
      Analysis.Converges (fun t => DualSupport.dual (u t)) g ∧
      ∀ x : Directions n, Tendsto (fun t => DualSupport.dual (u t) x.val) atTop (𝓝 (g x.val)) := by
  let w := fun t => DualSupport.dual (u t)
  have h₀ : w 0 = fun _ => a := by unfold w; rw [hu,sphere_value A.inner]
  have hS : Global P (rootDomain n) w := fun T hT => flow hn H hf E hT (S T hT)
  have hr (t : ℝ) (ht : 0 ≤ t) :
      Strict (u t) ∧ ∀ v, u t v = u t (directionOf v).val := by
    have h := S (t+1) (add_pos_of_nonneg_of_pos ht one_pos)
    have ht' : t ∈ Icc 0 (t+1) := ⟨ht,(lt_add_one _).le⟩
    exact ⟨strict h ht',h.radial t ht'⟩
  have hsign : Signed (speed F k p f) u := by
    intro y
    left
    intro t ht
    obtain ⟨hs,hR⟩ := hr t ht.le
    have hv := positive_speed E H hp A h₀ hS ht.le (ray (u t) y)
    unfold w at hv
    rw [relation hn H E hs hR] at hv
    by_contra! h
    exact (mul_neg_of_neg_of_pos (neg_neg_of_pos (div_pos (hs.dual_pos _) (hs.pos y))) h).not_ge
      hv.le
  obtain ⟨s,hs,hmem,hlim,hpt⟩ := S.smooth_limit B hsign
  have hs' : Strict s := ⟨hs,fun x => (hmem x).2⟩
  have hR (v : Ambient n) : s v = s (directionOf v).val := by
    refine tendsto_nhds_unique (hpt v) ((hpt _).congr' ?_)
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    exact ((hr t ht).2 v).symm
  have hpt' (x : Directions n) : Tendsto (fun t => DualSupport.dual (u t) x.val) atTop
      (𝓝 (DualSupport.dual s x.val)) := by
    obtain ⟨c,hc,hp',_⟩ := step_seven E H hp A h₀ hS x
    have he := (limit_normal x (fun t ht => (hr t ht).1) hs' hlim (A.inner.trans_le hc.1) hp').2
    rwa [he]
  refine ⟨DualSupport.dual s,⟨hs'.dual_strict.smooth,fun x => ⟨domain hs'.dual_strict _,?_⟩⟩,
    primal_limit B (fun t ht => (hr t ht).1) hpt',hpt'⟩
  obtain ⟨c,hc,hp',hint,_⟩ := step_seven E H hp A h₀ hS x
  exact stationary hint (speed_limit hn H hf E hr hs' hR hlim x (A.inner.trans_le hc.1) hp')

end PolarFlow

end Orlicz.Christoffel
