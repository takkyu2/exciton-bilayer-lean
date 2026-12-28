module

public import Exciton.SheenForce

/-! The response and factorization estimates use one distance kernel for all pairs. -/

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

variable {b₁ b₂ b₃ : Bool}

variable {t₀ : Point N → ℝ}

namespace Settings
variable {P : Tide h hu hw N} (q : P.Settings K ε η γ)
include q
include hN



theorem indicated_periodic (t : Point N → ℝ) (j : Point N) (ψ : ℂ) (C : Point N → Option Letter) :
    P.indicated hN (t+Pi.single j (2*Real.pi)) ψ C = P.indicated hN t ψ C := by
  rw [← q.imprint_eq hN,← q.imprint_eq hN]
  apply P.imprint_repeat
  intro o
  by_cases ho : o = j
  · right; simp [ho,realLift]
  left; simp [realLift,ho]

theorem indicated_turn (t : Point N → ℝ) (u : ℝ) (ψ : ℂ) (hc : clear C) :
    P.indicated hN (fun o => t o+u) ψ C = P.indicated hN t ψ C := by
  rw [← q.imprint_eq hN,← q.imprint_eq hN,
    show realLift (fun o => t o + u) = fun o => realLift t o + u from
      funext fun _ => Complex.ofReal_add ..,P.imprint_turn hN _ _ _ hc]

variable (hp : phaseRoom ψ) (hs : 128*(1+Real.pi*P.W) ≤ γ*Fintype.card (Point N))
include hp hs

theorem twin_near (t : Point N → ℝ) (i j : Point N) (b₁ b₂ : Bool) :
    ‖P.indicated hN t ψ (twinLetter i j b₁ b₂)-1‖ ≤ 641*γ := by
  have ht : coverBand (realLift t) := by simp [coverBand,realLift]
  exact (q.profile_real hN t hp).near_one
    (q.line_close hN ht (twin_clear i j b₁ b₂) hp i j (twin_support i j b₁ b₂))
    (P.line_smooth hN _ _ ψ) hs

theorem all_pairs (t : Point N → ℝ) (i j : Point N) (b₁ b₂ : Bool) :
    ‖P.indicated hN t ψ (twinLetter i j b₁ b₂) -
      P.indicated hN t ψ (solo i b₁ true) * P.indicated hN t ψ (solo j b₂ false)‖ ≤
      32768*γ * ((1/2:ℝ)^distance i j + 1/Fintype.card (Point N)) := by
  by_cases hd : 2 ≤ distance i j
  · have h₁ : distance i j-2+1 < distance i j := by omega
    exact (q.separated hN hp t h₁ b₁ b₂ hs).trans (by
      simpa only [Nat.sub_add_cancel hd] using
        long_price (k:=distance i j-2) (u:=1280) (v:=3201) q.pos.le
        (Nat.cast_nonneg (α:=ℝ) (Fintype.card (Point N))) (by norm_num) (by norm_num))
  let a := P.indicated hN t ψ (solo i b₁ true)
  let b := P.indicated hN t ψ (solo j b₂ false)
  let c := P.indicated hN t ψ (twinLetter i j b₁ b₂)
  have ha : ‖a-1‖ ≤ 641*γ := q.indicated_near hN hp hs t i b₁ true
  have hb : ‖b-1‖ ≤ 641*γ := q.indicated_near hN hp hs t j b₂ false
  have hc : ‖c-1‖ ≤ 641*γ := q.twin_near hN hp hs t i j b₁ b₂
  have h₀ : ‖a‖ ≤ 2 := by
    have hh := norm_le_norm_sub_add a 1
    rw [norm_one] at hh
    linarith [q.upper]
  have ht : ‖c-a*b‖ ≤ 2564*γ := by
    rw [show c-a*b = (c-1)-(a-1)-a*(b-1) by ring]
    refine (norm_sub_le ..).trans ?_
    rw [norm_mul]
    linarith [norm_sub_le (c-1) (a-1),mul_le_mul h₀ hb (norm_nonneg _) zero_le_two]
  have hk : (1:ℝ)/2 ≤ (1/2:ℝ)^distance i j := by
    have : distance i j = 0 ∨ distance i j = 1 := by omega
    rcases this with h|h <;> norm_num [h]
  have hs' : (1:ℝ)/2 ≤ (1/2:ℝ)^distance i j + 1/Fintype.card (Point N) :=
    hk.trans (le_add_of_nonneg_right (by positivity))
  have hp' := q.pos
  exact ht.trans ((show 2564*γ ≤ 32768*γ*(1/2) by linarith).trans
    (mul_le_mul_of_nonneg_left hs' (by positivity)))

end Settings
end Tide

end Atlas

end Exciton
