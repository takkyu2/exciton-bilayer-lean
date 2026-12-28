module

public import Exciton.CoupledEntries
public import Exciton.CoupledSum

/-! Thermal trace of the microscopic second-order law for two identical islands, with any complex field. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Coupled

open Cold Weak Magnet Virtual Circuit
open scoped ComplexOrder ComplexConjugate MatrixOrder Kronecker
variable {n k m : ℕ} {t s b c u : ℝ} {z w : ℂ}

variable {X E : Type} [Fintype X] [DecidableEq X] [Fintype E] {U : ℝ}
    {g : Net X E} {L : Finset X} {C : Mat X}

theorem spin_trace (h : Connected g U) (hl : Lᶜ.card < L.card)
    (hn : n + Lᶜ.card = L.card) (hc : C ≠ 0) (z w : ℂ) :
    let j := Virtual.bond h h hl hl C
    let A := (law h h L L C 1).submatrix (labels hn) (labels hn)
    (exp (z • A + w • mag n)).trace =
      Complex.exp (z*(Virtual.offset h h hl hl C 1 - j*(height n + height n))) *
        ∑ J ∈ range (n+1), ∑ p ∈ range (2*J+1), weight J p (z*j) w := by
  let j := Virtual.bond h h hl hl C
  let d := Virtual.offset h h hl hl C 1
  have he :
      z • (d • (1:Mat (Pair n)) + j • exchange n) + w • mag n =
        (z*(d-j*(height n+height n))) • (1:Mat (Pair n)) + tilted n (z*j) w := by
    rw [tilted,cas_exchange]
    module
  dsimp only
  rw [local_law h hl hn hc,he,Matrix.exp_add_of_commute _ _
    ((Commute.one_left _).smul_left _),Ribbon.exp_scalar,Matrix.smul_mul,
    Matrix.one_mul,trace_smul,smul_eq_mul,spin_sum]

end Coupled

end Exciton
