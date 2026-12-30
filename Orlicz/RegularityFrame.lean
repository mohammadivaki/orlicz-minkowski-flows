import Orlicz.RegularityCalculus
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # The evolution operator in a principal frame

The variable x indexes space and time. The frame diagonalizes the matrix of
principal radii at x. The derivative data only involve diagonal second
derivatives of scalar functions. The Codazzi tensor and the second derivatives
of the matrix of radii occur in the differentiations of the determinant
and of the squared norm of the Weingarten map.
-/

noncomputable section
namespace Orlicz.Regularity
open Finset
open scoped ContDiff

variable {X : Type} {n : ℕ}

def θ (h f : X → ℝ) (ϕ : ℝ → ℝ) (x : X) := f x * h x * ϕ (h x)
def V (h σ f : X → ℝ) (ϕ : ℝ → ℝ) (x : X) := θ h f ϕ x * σ x
def Q (h σ f : X → ℝ) (ϕ : ℝ → ℝ) (x : X) := V h σ f ϕ x / h x
def κ (r : X → Fin n → ℝ) (x : X) (i : Fin n) := (r x i)⁻¹
def T (r : X → Fin n → ℝ) (x : X) := ∑ i, κ r x i
def W (r : X → Fin n → ℝ) (x : X) := ∑ i, (κ r x i)^2
def β (ϕ : ℝ → ℝ) (s : ℝ) := 1/s + deriv ϕ s / ϕ s

/-- Uniform boundedness, also for components in an orthonormal frame. -/
def Uniform (u : X → ℝ) : Prop := ∃ M : ℝ, 0 < M ∧ ∀ x, |u x| ≤ M

def Frame.R (D : Frame n X) (h : X → ℝ) (x : X) :=
  ((h x)^2 + ∑ i, (D.G h x i)^2) / 2

def Frame.mixed (D : Frame n X) (h f : X → ℝ) (ϕ : ℝ → ℝ) (x : X) :=
  ∑ i, D.G h x i * D.G (θ h f ϕ) x i

/-- Bounds for functions of the support, the direction and first derivatives
on a compact positive support interval. The last inequality follows by
differentiating log Θ and substituting hᵢᵢ = rᵢ − h. -/
structure Coefficients (D : Frame n X) (h η : X → ℝ) (r : X → Fin n → ℝ)
    (f : X → ℝ) (ϕ : ℝ → ℝ) (C : ℝ) : Prop where
  one : 1 ≤ C
  rho : ∀ x, D.R h x ≤ C
  theta : ∀ x, θ h f ϕ x ∈ Set.Icc C⁻¹ C
  factor : ∀ x, f x * ϕ (h x) ∈ Set.Icc C⁻¹ C
  slope : ∀ x, -(β ϕ (h x) * θ h f ϕ x) ≤ C
  lowerReaction : ∀ x, η x * (n + h x * β ϕ (h x)) ≤ C
  upperReaction : ∀ x, (n + h x * β ϕ (h x) - 1) ≤ C ∧
    -(n + h x * β ϕ (h x) - 1) * η x ≤ C
  radial : ∀ x, (n + 1 : ℝ) * h x * θ h f ϕ x + D.mixed h f ϕ x ≤ C
  hessian : ∀ x i, -((n + 1 : ℝ) + D.H (fun z => Real.log (θ h f ϕ z)) x i) ≤
    C * (1 + r x i)

/-- The principal frame identities. The tensor A is the first covariant
derivative of r. Write Bᵢⱼ for the ii derivative of the jj entry of r. -/
structure Flow (n : ℕ) (h σ η : X → ℝ) (r : X → Fin n → ℝ) (f : X → ℝ) (ϕ : ℝ → ℝ)
    extends Frame n X where
  hn : 0 < n
  ph : ∀ x, 0 < h x
  pr : ∀ x i, 0 < r x i
  pf : ∀ x, 0 < f x
  pϕ : ∀ s, 0 < s → 0 < ϕ s
  det : ∀ x, σ x = ∏ i, r x i
  sh : toFrame.smooth h
  sη : toFrame.smooth η
  sf : toFrame.smooth f
  sϕ : ContDiffOn ℝ ∞ ϕ (Set.Ioi 0)
  sσ : toFrame.smooth σ
  sR : toFrame.smooth (toFrame.R h)
  sW : toFrame.smooth (W r)
  spatial : ∀ x i, toFrame.G η x i = 0 ∧ toFrame.H η x i = 0
  motion : toFrame.dt h = fun x => V h σ f ϕ x - η x * h x
  radii : ∀ x i, toFrame.H h x i = r x i - h x
  static : ∀ x, toFrame.dt f x = 0
  radiusTime : ∀ x, toFrame.dt (toFrame.R h) x =
    h x * toFrame.dt h x + ∑ i, toFrame.G h x i * toFrame.G (toFrame.dt h) x i
  radiusGrad : ∀ x i, toFrame.G (toFrame.R h) x i = r x i * toFrame.G h x i
  detTime : ∀ x, toFrame.dt σ x =
    σ x * ∑ i, κ r x i * (toFrame.H (toFrame.dt h) x i + toFrame.dt h x)
  A : X → Fin n → Fin n → Fin n → ℝ
  B : X → Fin n → Fin n → ℝ
  codazzi : ∀ x i j k, A x i j k = A x j i k
  radiusHess : ∀ x i, toFrame.H (toFrame.R h) x i =
    r x i * (r x i - h x) + ∑ j, toFrame.G h x j * A x j i i
  detGrad : ∀ x i, toFrame.G σ x i = σ x * ∑ j, κ r x j * A x i j j
  detHess : ∀ x i, toFrame.H (fun z => Real.log (σ z)) x i =
    (∑ j, κ r x j * (B x j i + r x j - r x i)) -
    ∑ j, ∑ k, κ r x j * κ r x k * (A x i j k)^2
  normTime : ∀ x, toFrame.dt (W r) x =
    -2 * ∑ i, (κ r x i)^3 * (toFrame.H (toFrame.dt h) x i + toFrame.dt h x)
  normGrad : ∀ x j, toFrame.G (W r) x j = -2 * ∑ i, (κ r x i)^3 * A x j i i
  normHess : ∀ x j, toFrame.H (W r) x j =
    ∑ i, (-2 * (κ r x i)^3 * B x j i +
      4 * (κ r x i)^3 * (∑ l, κ r x l * (A x j i l)^2) +
      2 * ∑ l, (κ r x i)^2 * (κ r x l)^2 * (A x j i l)^2)
  -- The support in the radial direction dominates the distance to the origin.
  radialSupport : ∀ x, ∃ y, 2 * toFrame.R h x ≤ (h y)^2
  -- The data f and 1/f and derivatives through order two are bounded on the sphere.
  bounded : Uniform f ∧ Uniform (fun x => (f x)⁻¹) ∧
    ∀ i, Uniform (fun x => toFrame.G f x i) ∧ Uniform (fun x => toFrame.H f x i)

variable {h σ η : X → ℝ} {r : X → Fin n → ℝ} {f : X → ℝ} {ϕ : ℝ → ℝ}
namespace Flow

variable (F : Flow n h σ η r f ϕ)

include F

theorem pκ (x : X) (i) : 0 < κ r x i := inv_pos.mpr (F.pr x i)
theorem pσ (x : X) : 0 < σ x := by rw [F.det]; exact prod_pos fun i _ => F.pr x i
theorem pθ (x : X) : 0 < θ h f ϕ x := mul_pos (mul_pos (F.pf x) (F.ph x)) (F.pϕ _ (F.ph x))
theorem pV (x : X) : 0 < V h σ f ϕ x := mul_pos (F.pθ x) (F.pσ x)
theorem pQ (x : X) : 0 < Q h σ f ϕ x := div_pos (F.pV x) (F.ph x)
theorem pW (x : X) : 0 < W r x := by
  let i : Fin n := ⟨0,F.hn⟩
  exact (pow_pos (F.pκ x i) 2).trans_le (single_le_sum (f:=fun i => (κ r x i)^2)
    (fun _ _ => sq_nonneg _) (mem_univ i))
theorem pR (x : X) : (h x)^2 ≤ 2 * F.R h x := by
  unfold Frame.R
  linarith only [sum_nonneg (s:=univ) (fun (i : Fin n) _ => sq_nonneg (F.G h x i))]

theorem sθ : F.smooth (θ h f ϕ) :=
  F.mul (F.mul F.sf F.sh) (F.chain F.sh F.ph F.sϕ).1

theorem thetaTime (x : X) : F.dt (θ h f ϕ) x = β ϕ (h x) * θ h f ϕ x * F.dt h x := by
  let i : Fin n := ⟨0,F.hn⟩
  have he := (F.chain F.sh F.ph F.sϕ)
  unfold θ β
  rw [(F.mulD (F.mul F.sf F.sh) he.1 x i).1, (F.mulD F.sf F.sh x i).1, F.static, (he.2 x i).1]
  have hp := F.ph x
  have hϕ := F.pϕ _ hp
  field_simp
  ring

theorem sV : F.smooth (V h σ f ϕ) := F.mul F.sθ F.sσ
theorem sQ : F.smooth (Q h σ f ϕ) := F.div F.sV F.sh F.ph
theorem cancel (x : X) (i) : κ r x i * r x i = 1 := inv_mul_cancel₀ (F.pr x i).ne'

def L (u : X → ℝ) (x : X) : ℝ :=
  F.dt u x - V h σ f ϕ x * ∑ i, κ r x i * F.H u x i
def Γ (u v : X → ℝ) (x : X) : ℝ := ∑ i, κ r x i * F.G u x i * F.G v x i

end Flow
end Orlicz.Regularity
