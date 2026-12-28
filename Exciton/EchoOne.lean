module

public import Exciton.EchoLine

/-! Local relative bounds with an unrestricted number of other transverse marks. -/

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

namespace Settings
variable {P : Tide h hu hw N} (q : P.Settings K ε η γ)
include q
include hN

theorem data_ne (A : Data N) (hp : phaseRoom ψ) (hz : ‖z₀‖ ≤ 2) :
    A.traceRatio P hN ψ z₀ ≠ 0 :=
  fun he => (q.disk A.strip A.fine hp hz).stable hN hz |>.live <| by
    rw [Scene.residual,show (P.atPoint A.angle A.letter ψ z₀).ratio hN P.m = 0 from he,zero_div]

theorem at_one {A B : Data N} (hh : A.localAt B i)
    (hp : phaseRoom ψ) (hz : ‖z₀‖ ≤ 2) :
    ‖B.traceRatio P hN ψ z₀ / A.traceRatio P hN ψ z₀ - 1‖ ≤ 4*γ := by
  have hf (Q : Data N) : (Q.scene P ψ z₀).Certified P.m K ε η :=
    q.disk Q.strip Q.fine hp hz
  have st (Q : Data N) : Stable adjacent (Q.scene P ψ z₀).cluster 6 (2*η)
      (Q.traceRatio P hN ψ z₀ / (A.scene P ψ z₀).signal ^ Fintype.card (Point N)) :=
    (hf Q).stable hN hz
  have he : 2*η*2^6 ≤ 1/64 := by linarith [q.small,q.upper,q.fine.base.error.err]
  have hn : (insert i (adjacent i)).card ≤ 9 := (card_insert_le ..).trans
    ((Nat.add_le_add_right (adjacent_card i) 1).trans (by decide))
  have ht := (st A).change_few (st B) he hn (Data.far P A B hh ψ z₀)
  rw [div_div_div_cancel_right₀ (pow_ne_zero _ (show (A.scene P ψ z₀).signal ≠ 0 from
    (hf A).fine.signal_ne hz))] at ht
  exact ht.trans (by linarith [q.small,q.fine.base.error.err])

end Settings

end Tide

end Atlas

end Exciton
