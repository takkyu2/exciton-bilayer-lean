module

public import Exciton.SheenAnalytic

/-! One-coordinate oscillation, including coincident coordinates. -/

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


variable (hp : phaseRoom ψ) (hg : 4*γ ≤ 1/1000000)
    (hs : 128*(1+Real.pi*P.W) ≤ γ*Fintype.card (Point N))

include hp hg

include hs

omit hg in
theorem indicated_near (t : Point N → ℝ) (i : Point N) (b₁ b₂ : Bool) :
    ‖P.indicated hN t ψ (solo i b₁ b₂)-1‖ ≤ 641*γ := by
  have ht : coverBand (realLift t) := by simp [coverBand,realLift]
  exact (q.profile_real hN t hp).near_one
    (q.line_close hN ht (solo_clear i b₁ b₂) hp i i (solo_off i b₁ b₂))
    (P.line_smooth hN _ _ ψ) hs

omit q hN hp hg hs in
theorem long_price {M u v : ℝ} {k : ℕ} (hp : 0 ≤ γ) (hm : 0 ≤ M)
    (hu : u ≤ 2560) (hv : v ≤ 25608) :
    u*γ*fade k + v*γ/M ≤ 32768*γ * ((1/2:ℝ)^(k+2) + 1/M) := by
  rw [mul_add,pow_add]
  refine add_le_add ?_ ?_
  · have he := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/16)
      (by norm_num : (1:ℝ)/16 ≤ 1/2) k
    rw [fade]
    calc
      _ ≤ 2560*γ*(2*(1/16:ℝ)^k) := by gcongr
      _ ≤ 2560*γ*(2*(1/2:ℝ)^k) := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg hp (show 0 ≤ (1/2:ℝ)^k by positivity)]
  rw [← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hp) hm

omit hg in
theorem imprint_bound (hv : coverBand φ) (ha : ∀ o, o ≠ j → realLift t₀ o = φ o)
    (i : Point N) (b₁ b₂ : Bool) (hγ : 4*γ ≤ 1/1000000) :
    ‖P.imprint hN φ ψ (solo i b₁ b₂) - P.indicated hN t₀ ψ (solo i b₁ b₂)‖ ≤
      32768*γ * ((1/2:ℝ)^distance i j + 1/Fintype.card (Point N)) := by
  by_cases hd : 2 ≤ distance i j
  · have h₁ : distance i j-2+1 < distance i j := by omega
    exact (q.far_change hN hp hγ hs hv ha h₁ b₁ b₂).trans (by
      simpa only [Nat.sub_add_cancel hd] using
        long_price (k:=distance i j-2) q.pos.le
        (Nat.cast_nonneg (α:=ℝ) (Fintype.card (Point N))) le_rfl le_rfl)
  have hh := norm_sub_le_norm_sub_add_norm_sub (P.imprint hN φ ψ (solo i b₁ b₂)) 1
    (P.indicated hN t₀ ψ (solo i b₁ b₂))
  rw [norm_sub_rev 1] at hh
  have hc := q.imprint_near hN hp hγ hs hv i j b₁ b₂ ha
  have he := q.indicated_near hN hp hs t₀ i b₁ b₂
  have hk : (1:ℝ)/2 ≤ (1/2:ℝ)^distance i j := by
    have : distance i j = 0 ∨ distance i j = 1 := by omega
    rcases this with h|h <;> norm_num [h]
  have hs' : (1:ℝ)/2 ≤ (1/2:ℝ)^distance i j + 1/Fintype.card (Point N) :=
    hk.trans (le_add_of_nonneg_right (by positivity))
  have hp' := q.pos
  exact hh.trans ((add_le_add hc he).trans ((show 10256*γ+641*γ ≤ 32768*γ*(1/2)
    by linarith).trans (mul_le_mul_of_nonneg_left hs' (by positivity))))

end Settings
end Tide

end Atlas

end Exciton
