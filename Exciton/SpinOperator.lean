module

public import Exciton.SpinEntry

/-! The complete two-step interaction on the product of spin multiplets. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Virtual

open Magnet Cold Weak
open scoped ComplexOrder ComplexConjugate Kronecker
variable {X Y E R : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [Fintype E] [Fintype R] {g : Net X E} {f : Net Y R}
    {m n : ℕ} {U : ℝ} {L : Finset X} {O' : Finset Y} {C : Matrix X Y ℂ}
    {M : Mat (Fixed X m)} {P : Mat (Fixed Y n)}
    {N : Mat (Fixed X (m+1))} {Q : Mat (Fixed Y (n+1))}
variable {a b : ℕ} {T : Mat (Fixed X a)} {W : Mat (Fixed Y b)}
    {A : Mat (Both X Y)} {r : ℤ}

def perturb (C : Matrix X Y ℂ) :=
  -(liftField (bridge C) + (liftField (bridge C))ᴴ)

def via (G A : Mat (Both X Y)) := -(A * G * A)

def virtualH (g : Net X E) (f : Net Y R) (U : ℝ) (C : Matrix X Y ℂ) :=
  via (green (unionH_hermitian g f U)) (perturb C)

omit [DecidableEq X] [DecidableEq Y] in
theorem via_eq {G : Mat (Both X Y)} (h : G.IsHermitian) (A : Mat (Both X Y)) :
    via G (-(A+Aᴴ)) = stays G A + via G A + (via G A)ᴴ := by
  simp only [via,stays,Matrix.neg_mul,Matrix.mul_neg,neg_neg,Matrix.add_mul,Matrix.mul_add,
    conjTranspose_mul,conjTranspose_neg,h.eq,Matrix.mul_assoc]
  abel

theorem virtual_eq (g : Net X E) (f : Net Y R) (U : ℝ) (C : Matrix X Y ℂ) :
    virtualH g f U C = returns g f U C + orientation g f U C + (orientation g f U C)ᴴ :=
  via_eq (green_hermitian _) _

theorem pair_adj {I : Type} [Fintype I] (A : Mat I) (u v : I → ℂ) :
    star u ⬝ᵥ Aᴴ *ᵥ v = conj (star v ⬝ᵥ A *ᵥ u) := by
  rw [← inner_swap]
  simp [dotProduct,mul_comm]

theorem no_first (C : Matrix X Y ℂ) (T : Mat (Fixed X a)) (W : Mat (Fixed Y b))
    (M : Mat (Fixed X m)) (P : Mat (Fixed Y n)) :
    star (population T W) ⬝ᵥ perturb C *ᵥ population M P = 0 := by
  rw [perturb,neg_mulVec,add_mulVec,dotProduct_neg,dotProduct_add,pair_adj,
    (grade_hop C).odd,(grade_hop C).odd,map_zero,add_zero,neg_zero]

def spinEntry (L : Finset X) (O' : Finset Y)
    (s j : ℂ) (δ : ℝ) (a b m n : ℕ) :=
  mainEntry X Y s j δ a b m n + outEntry L O' j a b m n + conj (outEntry L O' j m n a b)

theorem spin_entry (h : Connected g U) (hs : Alternating g L)
    (k : Connected f U) (ks : Alternating f O')
    (hx : Lᶜ.card < L.card) (hy : O'ᶜ.card < O'.card)
    (hma : Lᶜ.card ≤ m) (hmb : m ≤ L.card) (hna : O'ᶜ.card ≤ n) (hnb : n ≤ O'.card)
    (haa : Lᶜ.card ≤ a) (hab : a ≤ L.card) (hba : O'ᶜ.card ≤ b) (hbb : b ≤ O'.card)
    (hm : UnitState g U M) (hp : UnitState f U P) (ht : UnitState g U T) (hw : UnitState f U W) {δ : ℝ} (hc : Aligned L O' C δ) :
    star (population T W) ⬝ᵥ virtualH g f U C *ᵥ population M P =
    spinEntry L O' (offset h k hx hy C δ) (bond h k hx hy C) δ a b m n := by
  rw [spinEntry,virtual_eq,add_mulVec,add_mulVec,dotProduct_add,dotProduct_add,pair_adj,
    return_entry h hs k ks hx hy hma hmb hna hnb haa hab hba hbb hm hp ht hw hc,
    oriented_entry h hs k ks hx hy hma hmb hna hnb haa hab hba hbb hm hp ht hw,
    oriented_entry h hs k ks hx hy haa hab hba hbb hma hmb hna hnb ht hw hm hp]

end Virtual

end Exciton
