module

public import Exciton.CoupledUnits

/-! The physical thermal bond in a longitudinal field is the centered gas up to a scalar shift. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Coupled

open Cold Weak Magnet Virtual Circuit
open scoped ComplexOrder ComplexConjugate MatrixOrder Kronecker
variable {n m : ℕ} {t s b c u : ℝ} {z : ℂ}

open Thermal Defect
variable {v g : ℝ}

variable {I : Type} [Fintype I] [DecidableEq I]
  {A B D H P Q V : Mat I} {r a : ℝ}

variable {κ ε : ℝ}
open Fermi

open Filter Topology
variable {c₀ c₁ d : ℝ}
variable {U J H₀ H₁ b₀ b₁ F S : ℝ}

def driven (n : ℕ) (A : Mat (Pair n)) (b U F : ℝ) := (-b*U) • A + (b*F) • mag n

theorem located (hg : 0 < strength b U J) :
    2*strength b U J * center b U J F = b*F := by
  rw [center,mul_div_cancel₀ _ (show 2*strength b U J ≠ 0 by positivity)]

theorem driven_eq (n : ℕ) (a : ℂ) (hg : 0 < strength b U J) (F : ℝ) :
    ∃ d : ℂ, driven n (a • 1 + (J:ℂ) • exchange n) b U F =
      d • 1 + gas n (center b U J F) (strength b U J) := by
  let v := center b U J F
  let g := strength b U J
  refine ⟨(-b*U:ℝ)*a + g*(height n+height n) + g*((v^2-(n+1:ℝ):ℝ):ℂ),?_⟩
  have he := located (F:=F) hg
  rw [driven,gas,cost,cas_exchange,← he]
  simp only [← Complex.coe_smul,Complex.ofReal_neg,Complex.ofReal_mul,v,g,strength]
  module

variable {X E : Type} [Fintype X] [DecidableEq X] [Fintype E]
    {f : Net X E} {L : Finset X} {C : Mat X}

theorem heat_law (h : Connected f U) (hl : Lᶜ.card < L.card)
    (hn : n+Lᶜ.card = L.card) (hc : C ≠ 0) (hb : 0 < b) (hu : 0 < U) (F : ℝ) :
    let J := (Virtual.bond h h hl hl C).re
    ∃ d : ℂ, driven n ((law h h L L C 1).submatrix (labels hn) (labels hn)) b U F =
      d • 1 + gas n (center b U J F) (strength b U J) := by
  have he := Complex.pos_iff.mp (bond_pos h h hl hl hc)
  have hj : Virtual.bond h h hl hl C = ((Virtual.bond h h hl hl C).re:ℂ) :=
    Complex.ext rfl he.2.symm
  dsimp only
  rw [local_law h hl hn hc]
  have hg : 0 < strength b U (Virtual.bond h h hl hl C).re :=
    mul_pos (mul_pos hb hu) he.1
  have hh := driven_eq n (Virtual.offset h h hl hl C 1) hg F
  simpa only [← hj] using hh

end Coupled

end Exciton
