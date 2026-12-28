module

public import Exciton.EchoSum
public import Exciton.EchoReal

/-! The real reduced action satisfies a global coordinate bound for every fixed configuration of marks. -/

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

def reduced (hN : ∀ i, 3 ≤ N i) (C : Point N → Option Letter)
    (ψ z : ℂ) (t : Point N → ℝ) := P.action hN (fun i => (t i:ℂ)) C ψ z

omit [∀ i, NeZero (N i)] in
theorem motion_real (t : Point N → ℝ) (i j : Point N) (u v : ℝ) :
    motion (fun p => (t p:ℂ)) i j u v =
      fun p => ((t+Pi.single j v+Pi.single i u : Point N → ℝ) p : ℂ) := by
  funext p
  simp only [motion,Pi.add_apply,Pi.single_apply,Complex.ofReal_add]
  split_ifs <;> simp [add_right_comm]

namespace Settings
variable {P : Tide h hu hw N} (q : P.Settings K ε η γ)
include q
include hN

theorem flat (hc : clear C) (hp : phaseRoom ψ) (hz : ‖z₀‖ ≤ 2) :
    FlatBound (P.reduced hN C ψ z₀) (interaction γ) := by
  intro t i j u v hu hv
  have hh := q.mixed hN (θ:=fun p => (t p:ℂ)) (by simp) hc hp hz i j
    (x:=u) (y:=v) (in_inner.mpr (by simpa using hu)) (in_inner.mpr (by simpa using hv))
  simp only [Knots.diff,interaction,reduced]
  simpa only [← Complex.ofReal_zero,motion_real,Pi.single_zero,add_zero,Complex.norm_real,
    Real.norm_eq_abs] using hh

end Settings

end Tide

end Atlas

end Exciton
