import Orlicz.CounterVolSystem
import Orlicz.CounterVolMetric

/-! # The cap kernels and their angular derivatives -/

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Orlicz.Counter

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 650000

namespace Vol

variable {a b d x y z : ℝ} {K M : Phase → Pair} {F : ℝ → Pair} {B : ℝ × ℝ → Mat}
    {j : ℕ}

def proj (i : Fin 2) : Pair →L[ℝ] ℝ := ContinuousLinearMap.proj i

def row : Pair →L[ℝ] (Pair →L[ℝ] ℝ) :=
  (proj 0).smulRight (proj 0) + (proj 1).smulRight (proj 1)

theorem row_apply (u v : Pair) : row u v = u ⬝ᵥ v := by
  rw [dotProduct,Fin.sum_univ_two]
  rfl

def put (i : Fin 2) : ℝ →L[ℝ] Pair := ContinuousLinearMap.single ℝ (fun _ : Fin 2 => ℝ) i

def rows (u v : Pair) : Op Pair :=
  (put 0).comp (row u) + (put 1).comp (row v)

theorem rows_zero (u v w : Pair) : rows u v w 0 = row u w := by
  simp [rows,put,ContinuousLinearMap.single]

theorem rows_one (u v w : Pair) : rows u v w 1 = row v w := by
  simp [rows,put,ContinuousLinearMap.single]

theorem rows_invertible (u v : Pair) (h : u 0 * v 1 - u 1 * v 0 ≠ 0) :
    (rows u v).IsInvertible := by
  let A : Mat := Matrix.of ![u,v]
  have ha : IsUnit A := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (by
    rw [Matrix.det_fin_two]
    exact h))
  have he : ⇑(rows u v) = A.mulVec := by
    funext w i
    fin_cases i
    · exact (rows_zero u v w).trans (row_apply u w)
    exact (rows_one u v w).trans (row_apply v w)
  have hi : Function.Injective ⇑(rows u v) := by
    rw [he]
    exact Matrix.mulVec_injective_of_isUnit ha
  exact ContinuousLinearMap.isInvertible_iff_bijective.mpr
    ⟨hi,(LinearMap.injective_iff_surjective (f:=(rows u v).toLinearMap)).mp hi⟩

def point (a : ℝ) (p : Phase) := (p.1,a*p.2.1)

def arg (a : ℝ) (q : Phase × ℝ) : Phase := (q.1.1,a*q.1.2.1,q.1.1-q.2)

def ky (K : Phase → Pair) (p : Phase) : Pair := fderiv ℝ K p (0,1,0)
def kx (K : Phase → Pair) (p : Phase) : Pair := fderiv ℝ K p (1,0,1)

def two (a : ℝ) (K : Phase → Pair) (q : Phase × ℝ) : Op Pair :=
  rows (K (arg a q)) (ky K (arg a q))

theorem point_smooth (a : ℝ) : ContDiff ℝ ∞ (point a) :=
  contDiff_fst.prodMk (contDiff_const.mul contDiff_snd.fst)

theorem arg_smooth (a : ℝ) : ContDiff ℝ ∞ (arg a) :=
  contDiff_fst.fst.prodMk ((contDiff_const.mul contDiff_fst.snd.fst).prodMk
    (contDiff_fst.fst.sub contDiff_snd))

theorem ky_smooth (h : ContDiff ℝ (j+1 : ℕ) K) : ContDiff ℝ j (ky K) :=
  (h.fderiv_right (by simp)).clm_apply contDiff_const

theorem kx_smooth (h : ContDiff ℝ (j+1 : ℕ) K) : ContDiff ℝ j (kx K) :=
  (h.fderiv_right (by simp)).clm_apply contDiff_const

theorem two_smooth (a : ℝ) (h : ContDiff ℝ (j+1 : ℕ) K) :
    ContDiff ℝ j (two a K) := by
  have ha := (arg_smooth a).of_le (m:=j) (by simp)
  have hu := row.contDiff.comp ((h.of_le (by simp)).comp ha)
  have hv := row.contDiff.comp ((ky_smooth h).comp ha)
  exact (contDiff_const.clm_comp hu).add (contDiff_const.clm_comp hv)

theorem y_deriv (h : ContDiff ℝ (j+1 : ℕ) K) (x y t : ℝ) :
    HasDerivAt (fun s => K (x,s,t)) (ky K (x,y,t)) y :=
  ((h.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt
    (f:=fun s => (x,s,t)) y ((hasDerivAt_const _ _).prodMk
      ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _))))

theorem x_deriv (h : ContDiff ℝ (j+1 : ℕ) K) (x y t : ℝ) :
    HasDerivAt (fun s => K (s,y,s-t)) (kx K (x,y,x-t)) x :=
  ((h.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt
    (f:=fun s => (s,y,s-t)) x ((hasDerivAt_id' _).prodMk
      ((hasDerivAt_const _ _).prodMk ((hasDerivAt_id' _).sub_const t))))

theorem derivative_entry (h : ContDiff ℝ (j+1 : ℕ) K) (x y t : ℝ) (i : Fin 2) :
    deriv (fun s => K (x,s,t) i) y = ky K (x,y,t) i :=
  ((proj i).hasFDerivAt.comp_hasDerivAt y (y_deriv h x y t)).deriv

theorem transfer_rows {k : ℕ} (a : ℝ)
    (h : ContDiff ℝ (j+1 : ℕ) K) (hm : ContDiff ℝ (k+1 : ℕ) M)
    (he : ∀ x y t, 0 ≤ t → K (x,y,t) = M (x,y,t)) :
    TraceEq b (two a K) (two a M) := by
  intro p hp s hs
  have hv : ky K (p.1,a*p.2.1,p.1-s) = ky M (p.1,a*p.2.1,p.1-s) := by
    have hh := y_deriv h p.1 (a*p.2.1) (p.1-s)
    simp_rw [he _ _ _ (sub_nonneg.mpr hs.2)] at hh
    exact hh.unique (y_deriv hm _ _ _)
  simp only [two,arg,hv,he _ _ _ (sub_nonneg.mpr hs.2)]

end Vol

end Orlicz.Counter
