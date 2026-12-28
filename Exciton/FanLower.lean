module

public import Exciton.FanFiber

/-! Every component contains at least a half-spacing of ordinary sites. -/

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

omit [Fintype A] in
theorem own (i : A) (l : Fin (2*r)) : s ≤ (D.fiber s (some (i,l)) i).card := by
  have hb := before_end (s:=s) l
  have hs := NeZero.pos s
  let f : Fin s → Fin (len s r) := fun j =>
    ⟨start s l.val - 1 + j.val,by have := j.isLt; omega⟩
  apply le_trans (show s ≤ (univ : Finset (Fin s)).card by simp)
  apply card_le_card_of_injOn f
  · intro j hj
    refine mem_filter.mpr ⟨mem_univ _,D.of_interval ?_⟩
    have := j.isLt
    simp only [f,InBlock]
    omega
  intro k hk j hj he
  have hh := congrArg Fin.val he
  simp only [f] at hh
  exact Fin.ext (by omega)

omit [Fintype A] in
theorem main_sites (i : A) (hi : D.base i = none) :
    s-1 ≤ (D.fiber s (none : Option (Bud A r)) i).card := by
  have hr := NeZero.pos r
  have h : s ≤ len s r := by
    unfold len
    nlinarith
  let f : Fin (s-1) → Fin (len s r) := fun j => ⟨j.val,by have := j.isLt; omega⟩
  apply le_trans (show s-1 ≤ (univ : Finset (Fin (s-1))).card by simp)
  apply card_le_card_of_injOn f
  · intro j hj
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [D.of_begin (by simp only [f]; have := j.isLt; omega)]
    simp [hub,hi]
  exact fun _ _ _ _ he => Fin.ext (congrArg (Fin.val (n:=len s r)) he)

theorem wide (hi : ∃ i, D.base i = none) : (D.blocks s r).Wide s := by
  intro z
  rw [D.site_count]
  have hb (i : A) := single_le_sum (f:=fun j => (D.fiber s z j).card)
    (fun _ _ => Nat.zero_le _) (mem_univ i)
  rcases z with _|⟨i,l⟩
  · obtain ⟨j,hj⟩ := hi
    have he := (D.main_sites (s:=s) (r:=r) j hj).trans (hb j)
    simp only [ite_true]
    exact_mod_cast (show s ≤ 1 + ∑ i, (D.fiber s (none : Option (Bud A r)) i).card by omega)
  simpa using (Nat.cast_le (α:=ℝ)).mpr ((D.own (s:=s) i l).trans (hb i))

end Fan

end Grove

end Exciton
