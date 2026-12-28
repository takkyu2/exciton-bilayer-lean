module

public import Exciton.JoinProjection

/-! The exact Gram matrix of the physical wave functions is the fixed-sum spin projector. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Virtual

open Magnet Cold Weak
open scoped ComplexOrder ComplexConjugate Kronecker
variable {X Y E R : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [Fintype E] [Fintype R] {g : Net X E} {f : Net Y R}
    {m n : ℕ} {U : ℝ} {L : Finset X} {O' : Finset Y} {C : Matrix X Y ℂ}
variable {V : Major X Y} {δ β b t θ : ℝ} {r : ℕ}

abbrev Spins (L : Finset X) (O' : Finset Y) := Magnet.Band L × Magnet.Band O'

def totaling (L : Finset X) (O' : Finset Y) (r : ℕ) :=
  diagonal fun i : Spins L O' => if i.1.val + i.2.val = r then (1:ℂ) else 0

def canonicalFrame (h : Connected g U) (k : Connected f U) (L : Finset X) (O' : Finset Y)
    (V : Major X Y) (r : ℕ) : Matrix (Sector (X ⊕ Y) r) (Spins L O') ℂ :=
  (enter V r)ᴴ * productFrame h k L O'

theorem Reorder.retain (hv : Reorder V) (h : Connected g U) (k : Connected f U)
    (L : Finset X) (O' : Finset Y) (r : ℕ) :
    enter V r * (enter V r)ᴴ * productFrame h k L O' =
      productFrame h k L O' * totaling L O' r := by
  ext i j
  rw [totaling,mul_diagonal]
  change ((enter V r * (enter V r)ᴴ) *ᵥ (productFrame h k L O').col j) i =
    (productFrame h k L O').col j i * _
  rw [product_col,hv.project]
  split <;> simp

theorem Reorder.canonical (hv : Reorder V) (h : Connected g U) (hs : Alternating g L)
    (hx : Lᶜ.card ≤ L.card) (k : Connected f U) (ks : Alternating f O')
    (hy : O'ᶜ.card ≤ O'.card) (r : ℕ) :
    (canonicalFrame h k L O' V r)ᴴ * canonicalFrame h k L O' V r = totaling L O' r := by
  rw [canonicalFrame,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,
    ← Matrix.mul_assoc (enter V r),hv.retain,← Matrix.mul_assoc,
    (product_gap h hs hx k ks hy).orth,Matrix.one_mul]


end Virtual

end Exciton
