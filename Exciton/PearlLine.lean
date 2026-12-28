module

public import Exciton.PearlFactor
public import Exciton.SpireSum

/-! The same insertion ratio in the normalized microscopic profile. -/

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

theorem line_smooth (θ : Point N → ℂ) (C : Point N → Option Letter) (ψ : ℂ) :
    Differentiable ℂ (P.line hN θ C ψ) := by
  unfold line profile
  simp only [read_tag,tagged_eq]
  exact (tag_diff _ _ _ _ _).div_const _

namespace Settings
variable {P : Tide h hu hw N} (q : P.Settings K ε η γ)
include q
include hN


theorem message_eq (ht : coverBand θ) (ψ z : ℂ) (C : Point N → Option Letter) :
    P.line hN θ C ψ z / P.line hN θ (noneAt N) ψ z = P.message hN θ ψ z C := by
  have hu := norm_ne_zero_iff.mp (ne_of_eq_of_ne (q.unit hN ht) one_ne_zero)
  rw [q.line_eq hN ht,q.line_eq hN ht,mul_div_mul_right _ _ hu,message]

theorem single_ne (ht : coverBand θ) (hp : phaseRoom ψ) (hz : ‖z₀‖ ≤ 2)
    (i : Point N) (b₁ b₂ : Bool) :
    P.message hN θ ψ z₀ (solo i b₁ b₂) ≠ 0 :=
  div_ne_zero (q.curve_ne hN ht (solo_clear i b₁ b₂) hp hz) (q.curve_ne hN ht none_clear hp hz)

theorem single_norm (ht : coverBand θ) (hp : phaseRoom ψ) (hz : ‖z₀‖ ≤ 2)
    (i : Point N) (b₁ b₂ : Bool) :
    ‖P.message hN θ ψ z₀ (solo i b₁ b₂)‖ ≤ 2 := by
  have hh := norm_le_norm_sub_add (P.message hN θ ψ z₀ (solo i b₁ b₂)) 1
  rw [norm_one] at hh
  linarith [q.single hN ht hp hz i b₁ b₂,q.upper]

theorem factor_error (ht : coverBand θ) (hp : phaseRoom ψ) (hz : ‖z₀‖ ≤ 2)
    (hd : k₀+1 < Torus.distance i j) (b₁ b₂ : Bool) :
    ‖P.message hN θ ψ z₀ (twinLetter i j b₁ b₂) -
      P.message hN θ ψ z₀ (solo i b₁ true) * P.message hN θ ψ z₀ (solo j b₂ false)‖ ≤
      80*γ*fade k₀ := by
  have hh := q.double hN ht hp hz hd b₁ b₂
  have hn := mul_ne_zero (q.single_ne hN ht hp hz i b₁ true) (q.single_ne hN ht hp hz j b₂ false)
  rw [div_sub_one hn,norm_div,div_le_iff₀ (norm_pos_iff.mpr hn),norm_mul] at hh
  apply hh.trans
  have hs := mul_le_mul (q.single_norm hN ht hp hz i b₁ true)
    (q.single_norm hN ht hp hz j b₂ false) (norm_nonneg _) zero_le_two
  exact (mul_le_mul_of_nonneg_left hs (mul_nonneg
    (by linarith [q.pos] : 0 ≤ 20*γ) (fade_nonneg k₀))).trans_eq (by ring)

end Settings
end Tide

end Atlas

end Exciton
