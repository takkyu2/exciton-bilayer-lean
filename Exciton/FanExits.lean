module

public import Exciton.FanBound
public import Exciton.FanLower

/-! At most one exit in each direction, and a uniform bound on each mode score. -/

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

omit [Fintype A] [DecidableEq A] in
theorem exit_different (i : A) {l m : Fin (2*r)} (h : l.val < m.val) :
    D.rule s r i (peg s l).val ≠ D.rule s r i (peg s m).val := by
  have hs := NeZero.pos s
  have hp := peg_eq (s:=s) m
  have hq := peg_eq (s:=s) l
  let j : Fin (2*r) := ⟨m.val-1,by omega⟩
  have hj : j.val+1 = m.val := by change m.val-1+1=m.val; omega
  have he : start s m.val = start s j.val + 2*s := by rw [← start_next,hj]
  have hm : InBlock s (peg s m).val j := by unfold InBlock; omega
  intro hh
  rw [D.of_interval hm] at hh
  rcases D.rule_cases (peg s l).isLt.le i with ⟨_,h₁⟩|⟨k,hk,h₁⟩
  · exact D.hub_ne i j (h₁.symm.trans hh)
  have eh : k = j := (Prod.mk.inj (Option.some.inj (h₁.symm.trans hh))).2
  subst k
  have hle : start s l.val ≤ start s j.val := Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (by omega : l.val ≤ j.val)) _
  unfold InBlock at *
  omega

theorem exits_upper (z : Option (Bud A r)) :
    ((D.blocks s r).exits z).card ≤ Fintype.card A := by
  apply le_trans _ (card_univ (α:=A)).le
  apply card_le_card_of_injOn Prod.fst (fun _ _ => mem_univ _)
  rintro ⟨i,l⟩ hl ⟨j,m⟩ hm he
  change i = j at he
  subst j
  have hh : D.label (D.parent (i,peg s l)) = D.label (D.parent (i,peg s m)) :=
    (mem_filter.mp hl).2.trans (mem_filter.mp hm).2.symm
  rw [D.label_parent,D.label_parent] at hh
  congr 1
  apply Fin.ext
  exact le_antisymm (not_lt.mp fun h => D.exit_different i h hh.symm)
    (not_lt.mp fun h => D.exit_different i h hh)

theorem short (hs : 8 ≤ s) (hc : Fintype.card A ≤ 6) :
    (D.blocks s r).Short (8*s) := by
  intro z
  have h₁ := D.sites_upper (s:=s) z hc
  have h₂ := D.exits_upper (s:=s) z
  have he : (D.blocks s r).cost z ≤ 8*s := by unfold Blocks.cost; split <;> omega
  exact_mod_cast he

end Fan

end Grove

end Exciton
