module

public import Exciton.LadderMark

/-! The spin exchange has nonpositive off-diagonal entries throughout the allowed rectangle. -/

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

theorem spin_adjoint (h : Connected g U) (hs : Alternating g L)
    (k : Connected f U) (ks : Alternating f O') (hc : Aligned L O' C δ) :
    (law h k L O' C δ).IsHermitian := by
  have ht : (perturb C).IsHermitian := by
    rw [← threaded_one]
    exact threaded_adj _ _ (by simp)
  rw [← virtual_compress h hs k ks hc]
  simp only [IsHermitian,virtualH,via,conjTranspose_mul,conjTranspose_neg,
    conjTranspose_conjTranspose,ht.eq,(green_hermitian _).eq,Matrix.mul_assoc]

theorem spin_sign (h : Connected g U) (k : Connected f U)
    (hx : Lᶜ.card < L.card) (hy : O'ᶜ.card < O'.card)
    (hn : C ≠ 0) (δ : ℝ) (i j : Spins L O') (he : i ≠ j) :
    0 ≤ -(law h k L O' C δ) i j ∧ (step j i → 0 < -(law h k L O' C δ) i j) := by
  have hw := bond_pos h k hx hy hn
  have hd : ¬(i.1.val = j.1.val ∧ i.2.val = j.2.val) :=
    fun heq => he (Prod.ext (Subtype.ext heq.1) (Subtype.ext heq.2))
  rw [law,dite_eq_left (show Lᶜ.card < L.card ∧ O'ᶜ.card < O'.card from ⟨hx,hy⟩),Matrix.of_apply,spinEntry,mainEntry,ite_eq_right hd,zero_add,
    neg_add,← map_neg]
  have hh := outgoing_sign hw i j
  have ht := outgoing_sign hw j i
  exact ⟨add_nonneg hh.1 (conj_weak ht.1),fun hs =>
    add_pos_of_nonneg_of_pos hh.1 (conj_strict (ht.2 hs))⟩


end Virtual

end Exciton
