module

public import Exciton.FanBlocks

/-! Counting ordinary vertices of a component by summing over the arms. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Grove

open Fermi Cold Weak Magnet Virtual
open scoped ComplexOrder ComplexConjugate MatrixOrder Kronecker
variable {A : Type} [Fintype A] [DecidableEq A]
    {t U a b : ℝ} {s r : ℕ} [NeZero s] [NeZero r]

namespace Fan
variable (D : Fan A) {i j : A} {k : Fin (len s r)} {l : Fin (2*r)}
variable {z : Option (Bud A r)}

def fiber (s : ℕ) [NeZero s] (z : Option (Bud A r)) (i : A) : Finset (Fin (len s r)) :=
  univ.filter (fun k => D.rule s r i (k.val+1) = z)

theorem site_count (z : Option (Bud A r)) :
    ((D.blocks s r).sites z).card = (if z = none then 1 else 0) +
      ∑ i, (D.fiber s z i).card := by
  simp only [Blocks.sites,blocks,Finset.card_filter,Fintype.sum_option,Shaft,
    Fintype.sum_prod_type,fiber,label,eq_comm (a:=none)]

omit [Fintype A] in
theorem inside (hk : k ∈ D.fiber s (some (i,l)) i) : InBlock s (k.val + 1) l := by
  have he := (mem_filter.mp hk).2
  rcases D.rule_cases k.isLt i with ⟨h,h'⟩|⟨m,hm,h'⟩
  · exact (D.hub_ne i l (h'.symm.trans he)).elim
  have h : m = l := (Prod.mk.inj (Option.some.inj (h'.symm.trans he))).2
  exact h ▸ hm

omit [Fintype A] in
theorem outside (hn : z.map Prod.fst ≠ some i) (hk : k ∈ D.fiber s z i) : k.val+1 < s := by
  have he := (mem_filter.mp hk).2
  rcases D.rule_cases k.isLt i with ⟨h,h'⟩|⟨m,hm,h'⟩
  · exact h
  exact (hn (by rw [← he,h']; rfl)).elim

end Fan

end Grove

end Exciton
