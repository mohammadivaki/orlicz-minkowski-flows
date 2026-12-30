import Orlicz.ChristoffelDualFlow
import Orlicz.ChristoffelLimit
import Orlicz.ChristoffelMonotone

/-! # Step 7. The limiting hypersurface is stationary

We integrate the speed at a fixed normal of the original hypersurface.
To pass to the limit at this normal we use smooth convergence of the
polar supports and convergence of the corresponding polar normals.
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open ParabolicCurvature ParabolicCurvature.Analysis ParabolicCurvature.Evolution

namespace Orlicz.Christoffel

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000

variable {n k : ℕ} {a b p t T : ℝ} {F : (Fin n → ℝ) → ℝ}
    {f : Ambient n → ℝ} {P : Point n → ℝ} {u : ℝ → Ambient n → ℝ}

open Short (projection Endomorphism)
open Polar
namespace PolarFlow
variable {z : Point n}
set_option maxHeartbeats 1500000

open DualSupport (Strict ray)
open Continuation (directionOf)
variable {s : Ambient n → ℝ} {y : Directions n}

theorem speed_limit (hn : 0 < n) (H : Assumption51 F) (hf : PositiveSmooth f)
    (E : Speed k p f F P)
    (hu : ∀ t, 0 ≤ t → Strict (u t) ∧ ∀ v, u t v = u t (directionOf v).val)
    (hs : Strict s) (hR : ∀ v, s v = s (directionOf v).val)
    (hlim : Analysis.Converges u s) (x : Directions n) {c : ℝ} (hc : 0 < c)
    (hp : Tendsto (fun t => DualSupport.dual (u t) x.val) atTop (𝓝 c)) :
    Tendsto (fun t => P (data (DualSupport.dual (u t)) x.val)) atTop
      (𝓝 (P (data (DualSupport.dual s) x.val))) := by
  let v t := ray (DualSupport.dual (u t)) x
  let y := ray (DualSupport.dual s) x
  obtain ⟨hv,he⟩ := limit_normal x (fun t ht => (hu t ht).1) hs hlim hc hp
  have hj : Tendsto (fun t => data (u t) (v t).val) atTop (𝓝 (data s y.val)) :=
    Ray.moving_jet hs.smooth hlim le_rfl hv
  have hd : Tendsto (fun t => u t (v t).val) atTop (𝓝 (s y.val)) :=
    ((show Continuous (fun z : Point n => z.1.2.1) from continuous_fst.snd.fst).tendsto _).comp hj
  have hq : Tendsto (fun t => speed F k p f (data (u t) (v t).val)) atTop
      (𝓝 (speed F k p f (data s y.val))) :=
    ((smooth hn H hf k p).continuousOn.continuousAt
      ((rootDomain_open n).mem_nhds (domain hs y))).tendsto.comp hj
  have hg := relation hn H E hs hR y
  rw [show ray s y = x from hs.reverse' _,he] at hg
  rw [hg]
  refine (((hp.div hd (hs.pos y).ne').neg).mul hq).congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  have hm := relation hn H E (hu t ht).1 (hu t ht).2 (v t)
  rw [show ray (u t) (v t) = x from (hu t ht).1.reverse' _] at hm
  exact hm.symm

theorem steady (hn : 0 < n) (H : Assumption51 F) (hf : PositiveSmooth f)
    (hp : (k:ℝ)+1 < p) (E : Speed k p f F P)
    (A : Spheres P a b) (hu : u 0 = (fun _ => a⁻¹))
    (S : Global (speed F k p f) (rootDomain n) u) (B : Bounds (rootDomain n) (Ici 0) u) :
    ∃ g, Steady P (rootDomain n) g := by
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
  refine ⟨DualSupport.dual s,hs'.dual_strict.smooth,fun x => ⟨domain hs'.dual_strict _,?_⟩⟩
  obtain ⟨c,hc,hp',hint,_⟩ := step_seven E H hp A h₀ hS x
  exact stationary hint (speed_limit hn H hf E hr hs' hR hlim x (A.inner.trans_le hc.1) hp')

end PolarFlow

end Orlicz.Christoffel
