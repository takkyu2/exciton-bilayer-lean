module

public import Exciton.SlotPressure

/-! Uniform control of the twist-dependent pressure difference. The absolute scalar offsets cancel. -/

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
variable {d : Bool} {s r : ℕ} [NeZero s] [NeZero r] {i j : ℕ} {b u : Bool}

variable {a a' : Arm d} {k k' : Fin (len s r)} {j₀ j₁ : Fin (2*r)}
  {p q : Spot} {t v : ℤ} {x y : Wood d s r}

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

variable {ω a₅ : ℝ}


theorem pressure_difference (d : Bool) (hω : 0 < ω) (ho : ω ≤ 1/2) (hs : 32 ≤ ω*s)
    {a : ℝ} (ha : 0 < a) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ∀ (N : Axis d → ℕ) [∀ i, NeZero (N i)],
    (∀ i, 3 ≤ N i) → (∀ i, Even (side s r i * N i)) →
    ∀ (m : ℕ) (β v : ℝ), Tile.Interior ω (Fintype.card (Sites s r N)) m →
    β*v^2 = a*U → |v| ≤ ε →
    ∀ (ρ ρ' : Axis d → ℝ) (F κ : ℝ), κ ≠ 0 →
    let z := fun ρ => blockZ h hu hw ρ N a κ F m
    let Z := microscopic h w N m v β U
    0 < z ρ ∧
      |(Real.log (Z ρ) - Real.log (Z ρ')) - (Real.log (z ρ) - Real.log (z ρ'))| ≤
        C * |v| * Fintype.card (Point N) := by
  obtain ⟨C,ε,hC,hε,hp⟩ := pressure h hu hw d hω ho hs ha
  refine ⟨2*C,ε,by positivity,hε,?_⟩
  intro N _ hn he m β v hm ht hv ρ ρ' F κ hk z Z
  have h₁ := hp N hn he m β v hm ht hv ρ F κ hk
  have h₂ := hp N hn he m β v hm ht hv ρ' F κ hk
  refine ⟨h₁.1,?_⟩
  rw [show Real.log (Z ρ) - Real.log (Z ρ') - (Real.log (z ρ) - Real.log (z ρ')) =
      (Real.log (Z ρ) - absoluteShift h hu hw hn m β a F - Real.log (z ρ)) -
      (Real.log (Z ρ') - absoluteShift h hu hw hn m β a F - Real.log (z ρ')) by ring]
  exact (abs_sub _ _).trans ((add_le_add h₁.2 h₂.2).trans_eq (by ring))

end Atlas

end Exciton
