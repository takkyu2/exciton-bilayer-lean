module

public import Exciton.SpireFrame

/-! Separating the exponential of the reference action from the discrete projection sum. -/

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


theorem sum_action (hn : Fintype.card (Sites s r N) < n₀)
    (hs : 128*(1+Real.pi*P.W) ≤ γ*Fintype.card (Point N))
    (t : Point N → ℝ) (hc : clear C) (u v : Point N)
    (hq : ∀ o, o ≠ u → o ≠ v → C o = none) :
    let H := fun j : Fin n₀ => (q.profile_real hN t (room_mesh j)).bottom
    let m := area (Fintype.card (Point N)) (Real.pi*P.W) * ∑ j, Real.exp (H j)
    ‖(n₀:ℂ)*breadth P.W*P.sample (realLift t) C /
      (P.symbol (realLift t) C * P.radius hN (realLift t)) - m‖ ≤ 2053*γ*m := by
  let G := windowed h hu hw P.ρ P.β P.v P.κ₀ P.m (realLift t) C P.W (Complex.ofReal (P.a*P.F))
    (P.symbol (realLift t) C * P.radius hN (realLift t)) (n:=n₀)
  have ht : ∀ o, |(realLift t o).im| ≤ 1 := by simp [realLift]
  have he := bottom_sum (G:=G) (fun j : Fin n₀ => q.profile_real hN t (room_mesh j))
    (fun j => q.profile_pos hN t (room_mesh j)) hs
    (fun j => q.line_close hN ht hc (room_mesh j) u v hq)
    (fun j => windowed_smooth h hu hw P.ρ _ _ _ _ _ _ _ _ _ j)
  dsimp only [G] at he
  rw [window_extract h hu hw P.ρ hn q.span] at he
  exact he

theorem sum_plain (hn : Fintype.card (Sites s r N) < n₀)
    (hs : 128*(1+Real.pi*P.W) ≤ γ*Fintype.card (Point N)) (t : Point N → ℝ) :
    let H := fun j : Fin n₀ => (q.profile_real hN t (room_mesh j)).bottom
    let m := area (Fintype.card (Point N)) (Real.pi*P.W) * ∑ j, Real.exp (H j)
    |(n₀:ℝ)*breadth P.W*(P.sample (realLift t) (noneAt N)).re /
      ‖P.basisValue hN (realLift t)‖ - m| ≤ 2053*γ*m := by
  have he := q.sum_action hN hn hs t none_clear 0 0 (fun _ _ _ => rfl)
  dsimp only at he ⊢
  have hh := (Complex.abs_re_le_norm _).trans he
  simpa only [symbol,none_label,one_mul,radius,Complex.sub_re,Complex.div_ofReal_re,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.natCast_re,
    Complex.natCast_im,Complex.mul_im,mul_zero,zero_mul,sub_zero,add_zero] using hh

end Settings
end Tide

end Atlas

end Exciton
