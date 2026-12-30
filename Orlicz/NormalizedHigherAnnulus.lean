import Orlicz.NormalizedHigherSchauder
import ParabolicCurvature.ParabolicRegularity

/-! # The polar equation on an annulus

A bounded positive multiplier with Lipschitz constant at most L enters the
operator through the parameter c(t) = η(t)/L. We choose L large enough
that c takes values in [0,1]. The extra term (L c − 1)u is independent
of the Hessian. Thus ellipticity and concavity are unchanged.
-/

noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise
open ChristoffelMinkowski ChristoffelMinkowski.Spherical ChristoffelMinkowski.Short
open TauCeti.PDE

namespace ParabolicCurvature.Analysis.EK

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 850000

attribute [local instance] derivativesGroup derivativesSpace bilinearGroup bilinearSpace
  dualGroup dualSpace derivativesFinite

open LabelFlow Continuation

variable {n : ℕ} {G : Point n → ℝ} {Ω K : Set (Point n)}
    {U P : Set (Ambient n)} {r T : ℝ} {J : Set (Jet n)}

def perturbed (G : Point n → ℝ) (L : ℝ) (q : Jet n) :=
  eval G q + (L * q.2.1 - 1) * q.2.2.1

theorem perturbed_matrix (G : Point n → ℝ) (L : ℝ) (q : Jet n) :
    matrixPartialDeriv (fun R => perturbed G L (q.1,q.2.1,q.2.2.1,q.2.2.2.1,R)) q.2.2.2.2 =
      matrix G q := by
  ext i j
  rw [matrix,matrixPartialDeriv_apply,matrixPartialDeriv_apply]
  exact deriv_add_const _

theorem perturbed_estimate (ho : IsOpen Ω) (hg : ContDiffOn ℝ ∞ G Ω)
    (he : Parabolic G Ω) (hconc : Concave G Ω) (hc : IsCompact J) (hj : J ⊆ domain Ω)
    (hu : IsOpen U) (hp : IsCompact P) (hpu : P ⊆ U) (hr : 0 < r) (L : ℝ) (m : ℕ) :
    ∃ B ≥ 0, ∀ {w : Ambient n → ℝ → ℝ} {c : ℝ → ℝ},
      SpatialSchauder.Solves U J (perturbed G L) 0 r w c →
      (∀ t ∈ Ioc (0 : ℝ) r, DifferentiableAt ℝ c t ∧ |deriv c t| ≤ 1) →
      (∀ t ∈ Ioc (0 : ℝ) r, ∀ s ∈ Ioc (0 : ℝ) r, dist (c t) (c s) ≤ dist t s) →
      ∀ x ∈ P, ‖iteratedFDeriv ℝ m (fun y => w y r) x‖ ≤ B := by
  obtain ⟨l,H,hl,hH,hpar⟩ := ellipticity ho hg he hc hj
  have hs : ContDiffOn ℝ ∞ (perturbed G L) (domain Ω) :=
    (eval_smooth ho hg).add (((contDiffOn_const.mul contDiffOn_snd.fst).sub
      contDiffOn_const).mul contDiffOn_snd.snd.fst)
  refine SpatialSchauder.parameter_estimates (Nat.succ_pos n) (domain_open ho) hs ?_
    hc hj hl hH (fun q hq => by rw [perturbed_matrix]; exact hpar q hq) hu hp hpu hr m
  intro x t z p A B hA hB a ha
  obtain ⟨h₁,h₂⟩ := fiber hconc x t z p A B hA hB a ha
  refine ⟨h₁,?_⟩
  simp only [perturbed,eval]
  linarith only [h₂]

/-- A fixed positive time margin yields estimates independent of the final time. -/
theorem perturbed_later (ho : IsOpen Ω) (hg : ContDiffOn ℝ ∞ G Ω)
    (he : Parabolic G Ω) (hconc : Concave G Ω) (hc : IsCompact K) (hj : K ⊆ Ω)
    (hp : IsCompact P) (hpo : P ⊆ offZero n) (hu : IsCompact U) (huP : U ⊆ interior P)
    (hr : 0 < r) (L : ℝ) (m : ℕ) :
    ∃ C : ℝ, ∀ (T : ℝ) (u : ℝ → Ambient n → ℝ) (c : ℝ → ℝ),
      (∀ t ∈ Ioo (0 : ℝ) T, c t ∈ Icc (0 : ℝ) 1) →
      (∀ t ∈ Ioo (0 : ℝ) T, DifferentiableAt ℝ c t ∧ |deriv c t| ≤ 1) →
      (∀ t ∈ Ioo (0 : ℝ) T, ∀ s ∈ Ioo (0 : ℝ) T, dist (c t) (c s) ≤ dist t s) →
      (∀ t ∈ Ioo (0 : ℝ) T, ∀ x : Ambient n, x ≠ 0 → ContDiffAt ℝ ∞ u.uncurry (t,x)) →
      (∀ t ∈ Ioo (0 : ℝ) T, Radial.OnRays (u t)) →
      (∀ t ∈ Ioo (0 : ℝ) T, ∀ x : Directions n, data (u t) x.val ∈ K) →
      (∀ t ∈ Ioo (0 : ℝ) T, ∀ x : Directions n,
        HasDerivAt (fun s => u s x.val)
          (G (data (u t) x.val) + (L*c t - 1) * u t x.val) t) →
      ∀ b ∈ Ico r T, ∀ x ∈ U, ‖iteratedFDeriv ℝ m (u b) x‖ ≤ C := by
  obtain ⟨C,_,hC⟩ := perturbed_estimate ho hg he hconc (jets_compact hp hpo hc)
    (jets_inside hpo hj) isOpen_interior hu huP hr L m
  refine ⟨C,?_⟩
  intro T u c hc hdc hl hs hray hk heq b hb x hx
  let a := b-r
  have ht (t : ℝ) (h : t ∈ Ioc (0 : ℝ) r) : t+a ∈ Ioo 0 T := by
    unfold a
    constructor <;> linarith [hb.1,hb.2,h.1,h.2]
  let d := fun s => c (s+a)
  have hd (t) (h : t ∈ Ioc (0 : ℝ) r) : DifferentiableAt ℝ d t ∧ |deriv d t| ≤ 1 := by
    have H := hdc _ (ht t h)
    have h' : HasDerivAt d (deriv c (t+a)) t := by
      simpa only [mul_one] using! H.1.hasDerivAt.comp t ((hasDerivAt_id' t).add_const a)
    exact ⟨h'.differentiableAt,h'.deriv.symm ▸ H.2⟩
  have hdl (t) (h : t ∈ Ioc (0 : ℝ) r) (s) (k : s ∈ Ioc (0 : ℝ) r) :
      dist (d t) (d s) ≤ dist t s := by
    simpa only [dist_add_right] using hl _ (ht t h) _ (ht s k)
  have hw : SpatialSchauder.Solves (interior P) (jets P K) (perturbed G L) 0 r (window u a) d := by
    constructor
    · rintro ⟨y,t⟩ ⟨hy,h⟩
      exact (hs _ (ht t h) y (hpo (interior_subset hy))).comp
        (f:=fun z : Ambient n × ℝ => (z.2+a,z.1)) (y,t)
        ((contDiffAt_snd.add contDiffAt_const).prodMk contDiffAt_fst)
    · rintro ⟨y,t⟩ ⟨hy,h⟩
      exact jet_mem (hray _ (ht t h)) (hpo (interior_subset hy)) (interior_subset hy)
        (hc _ (ht t h)) (hk _ (ht t h) _)
    rintro ⟨y,t⟩ ⟨hy,h⟩
    have hn : y ≠ 0 := hpo (interior_subset hy)
    have hh := ht t h
    have hh' : HasDerivAt (fun s => u s y)
        (G (data (u (t+a)) (directionOf y).val) + (L*c (t+a) - 1) *
          u (t+a) (directionOf y).val) (t+a) :=
      (heq _ hh _).congr_of_eventuallyEq
        (eventually_of_mem (Ioo_mem_nhds hh.1 hh.2) fun s h' => ray_val (hray s h') hn)
    have hd' := hh'.comp t ((hasDerivAt_id' t).add_const a)
    rw [mul_one] at hd'
    change deriv (window u a y) t =
      eval G (jetAt (c (t+a)) (u (t+a)) y) + (L*c (t+a) - 1) * u (t+a) y
    rw [ray_eval (hray _ hh) hn,ray_val (hray _ hh) hn]
    exact hd'.deriv
  simpa only [a,window,add_sub_cancel] using hC hw hd hdl x hx

end ParabolicCurvature.Analysis.EK
