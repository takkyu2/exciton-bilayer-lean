module

public import Exciton.EchoCurve
public import Exciton.EchoSchwarz

/-! Two complex variations at cells which may coincide. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Atlas
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000

open Grove Grove.Fan
variable {d : Bool} {s r : ℕ} [NeZero s] [NeZero r] {i j : ℕ} {b : Bool}

variable {a a' : Arm d} {k k' : Fin (len s r)} {j₀ j₁ : Fin (2*r)}
  {t v : ℤ} {x y : Wood d s r}

open Torus
variable {i₀ i₁ : Axis d}

variable {c c' : Full d s r} {a₀ a₁ : Cell d s r}

open Magnet Cold Embed Spread
variable {U w : ℝ} {h : Wide s r} {hu : 0 < U} {hw : 0 < w}
  {e f : Duo d s r} {l : Lone d s r}

variable {m n : Twig d s r} {j₁' : Plot d s r}

variable {i₂ : Axis d}

open Fermi Virtual

variable {N : Axis d → ℕ} [∀ i, NeZero (N i)] {o o' o₀ o₁ : Point N}
    {l' : Lone d s r}

variable {v₀ v₁ : Channel s r N} {z₀ z₁ : SmallEdge d s r}
    {a₂ a₃ : Place s r N}

open Coupled
variable {i₃ i₄ : Rack d s r} {σ τ : Board s r N}

variable (h : Wide s r) (hu : 0 < U) (hw : 0 < w)

open Desk
variable (hN : ∀ i, 3 ≤ N i) (ρ : Axis d → ℝ)

variable {a₄ F : ℝ} {ζ : ℂ}

open scoped Kronecker ComplexConjugate ComplexOrder
variable {κ : ℝ}

open Layout Thermal Ribbon Expansion
variable {δ : BayPair h hu hw N → ℝ} {z z' : ℂ} {β τ₀ a : ℝ}
  {S R : Finset (Place s r N)} {I : Finset (BayPair h hu hw N)}
  {M : Mat (Fock (Sites s r N))} {J : Mat (Fock (Sites s r N) × Board s r N)}

open Partitioned Clockwork Filter Topology
variable {Q Q' B B' : Finset (Point N)} {n₀ : ℕ} {l₀ : List (Event N)}
    {θ : Point N → ℂ} {C : Point N → Option Letter}

namespace Tide
open Glide Reservoir
variable {h : Wide s r} {hu : 0 < U} {hw : 0 < w}
variable (P : Tide h hu hw N)
variable {K ε η γ : ℝ} {θ₀ : Point N → ℂ} {ψ z₀ : ℂ}

variable {φ : Point N → ℂ}

open Knots
variable {i : Point N} {k₀ : ℕ}

variable {j : Point N} {x y x' y' : ℂ}

def motion (θ : Point N → ℂ) (i j : Point N) (x y : ℂ) (t : Point N) :=
  θ t + (if t = i then x else 0) + (if t = j then y else 0)

section
omit [∀ i, NeZero (N i)]

theorem motion_strip (hr : ∀ t, (θ t).im = 0) (i j : Point N) (hx : x ∈ Knots.inner)
    (hy : y ∈ Knots.inner) (t : Point N) : |(motion θ i j x y t).im| ≤ 1 := by
  have ha := (Complex.abs_im_le_norm x).trans_lt (in_inner.mp hx)
  have hb := (Complex.abs_im_le_norm y).trans_lt (in_inner.mp hy)
  unfold motion
  split <;> split <;> simp only [Complex.add_im,Complex.zero_im,hr,abs_le] <;>
    constructor <;> linarith [abs_lt.mp ha,abs_lt.mp hb]

def varied (i j : Point N) (hr : ∀ t, (θ t).im = 0) (hc : clear C)
    (hx : x ∈ Knots.inner) (hy : y ∈ Knots.inner) : Data N :=
  ⟨motion θ i j x y,C,motion_strip hr i j hx hy,hc⟩

theorem varied_local (i j : Point N) (hr : ∀ t, (θ t).im = 0) (hc : clear C)
    (hx : x ∈ Knots.inner) (hx' : x' ∈ Knots.inner) (hy : y ∈ Knots.inner) :
    (varied i j hr hc hx hy).localAt (varied i j hr hc hx' hy) i := by
  intro o ho
  exact ⟨by simp [varied,motion,ho],rfl⟩

theorem varied_disk (hr : ∀ t, (θ t).im = 0) (hc : clear C)
    (hx : x ∈ Knots.inner) (hy : y ∈ Knots.inner) (hy' : y' ∈ Knots.inner)
    (hd : k₀+1 < distance i j) :
    (varied i j hr hc hx hy).sameOn (varied i j hr hc hx hy') i k₀ := by
  intro o ho
  have he : o ≠ j := by rintro rfl; omega
  exact ⟨by simp [varied,motion,he],rfl⟩

end

def response (hN : ∀ i, 3 ≤ N i) (θ : Point N → ℂ) (C : Point N → Option Letter)
    (ψ z : ℂ) (i j : Point N) (x y : ℂ) :=
  P.curve hN (motion θ i j x y) C ψ z

end Tide

end Atlas

end Exciton
