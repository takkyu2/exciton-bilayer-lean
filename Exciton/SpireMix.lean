module

public import Exciton.SpireBasis
public import Exciton.VaultLocal

/-! The same relative error over the entire lattice, after fixing both microscopic numbers. -/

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

namespace Settings
variable {P : Tide h hu hw N} (q : P.Settings K ε η γ)
include q
include hN


theorem mixture (hs : 128*(1+Real.pi*P.W) ≤ γ*Fintype.card (Point N)) :
    Mixture (N:=N) (side s r) P.coupling P.ρ (10^27*γ)
      (density h hu hw P.ρ P.m P.β P.v P.κ₀) := by
  let n := Fintype.card (Sites s r N) + 1
  have hn : Fintype.card (Sites s r N) < n := Nat.lt_succ_self _
  let : NeZero n := ⟨(Nat.zero_lt_of_lt hn).ne'⟩
  let A := area (Fintype.card (Point N)) (Real.pi*P.W)
  have ha : 0 < A := area_pos (by positivity) (q.profile_real hN 0 room_zero).arc_radius
  have hb := breadth_positive q.span
  have hc := q.mass_pos hN
  let d₀ := Real.exp (P.β*(building h hu hw N).offset)
  have hd : 0 < d₀ := Real.exp_pos _
  let α := (n:ℝ)*breadth P.W
  have hl : 0 < α := mul_pos (Nat.cast_pos.mpr (Nat.zero_lt_of_lt hn)) hb
  let H := fun (j : Fin n) (t : Point N → ℝ) => (q.profile_real hN t (room_mesh j)).bottom
  refine ⟨n,inferInstance,A*P.constantMass hN/(α*d₀),by positivity,H,
    fun j => ⟨fun t u => (q.branch_bound hN (room_mesh j) t u).trans
      (mul_le_mul_of_nonneg_right (by linarith [q.pos]) (strain_nn u)),
      q.branch_local hN (room_mesh j)⟩,fun t => ?_⟩
  have hv : 0 < ‖P.basisValue hN (realLift t)‖ :=
    norm_pos_iff.mpr (q.basic hN (by simp [realLift]))
  have hp := mass_error hl ha hd hv hc (P.scale_mass hN t) (q.sum_plain hN hn hs t)
  refine hp.trans (mul_le_mul_of_nonneg_right (by linarith [q.pos]) ?_)
  positivity

end Settings
end Tide

end Atlas

end Exciton
