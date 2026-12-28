module

public import Exciton.FanCore

/-! Microscopic separation of exchange scales with constants independent of the number of leaves. -/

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

theorem outer (hs : 8 ≤ s) (hc : Fintype.card A ≤ 6) (hi : ∃ k, D.base k = none)
    (ht : 0 < t) (i j : A) :
    let x := endSite s r i
    let y := endSite s r j
    Blocks.Rates (D.tree s r) ht (Matrix.single x y 1) (1/(256*s)) (64/s) ∧
    Blocks.Rates (D.tree s r) ht (doubleTip x y) (1/(128*s)) (256/s) := by
  have hp : 0 < (s:ℝ) := by exact_mod_cast NeZero.pos s
  have hw := D.wide (s:=s) (r:=r) hi
  have hh := D.short (r:=r) hs hc
  have he := (D.blocks s r).single ht hp (by positivity) hw hh (end_mem i) (end_mem j)
  have hd := (D.blocks s r).double ht hp (by positivity) hw hh (end_mem i) (end_mem j)
  exact ⟨he.weaken (by field_simp; linarith) (by field_simp; linarith),
    hd.weaken (by field_simp; linarith) (by field_simp; linarith)⟩

theorem inner (hs : 8 ≤ s) (hc : Fintype.card A ≤ 6) (hi : ∃ k, D.base k = none)
    (ht : 0 < t) :
    Blocks.Rates (D.tree s r) ht (parallel (D.core s r))
      (s*span A r/2704) (16*s*span A r) := by
  have hp : 0 < (s:ℝ) := by exact_mod_cast NeZero.pos s
  let M := D.core s r ∩ majority (Shaft A s r) (Bud A r)
  have hm : len s r ≤ M.card := by obtain ⟨i,h⟩ := hi; exact D.core_count h
  have hm' : M.Nonempty := card_pos.mp ((middle s r).1.trans_le ((middle s r).2.trans hm))
  have he := (D.blocks s r).mirror ht hp (by positivity) (D.wide hi) (D.short hs hc)
    (show M ⊆ D.core s r from inter_subset_left) inter_subset_right hm'
  have heq : (Fintype.card (Bud A r) : ℝ)+1 = span A r := by
    rw [leaf_count,span]
    push_cast; rfl
  rw [heq] at he
  apply he.weaken _ (by linarith)
  have hx : (4:ℝ)*s*r ≤ M.card := by unfold len at hm; exact_mod_cast hm
  have h₁ : 4*(s:ℝ)*span A r ≤ 13*M.card := by
    have h₂ := mul_le_mul_of_nonneg_left (span_le (r:=r) hc) hp.le
    linarith
  have h₂ := span_pos A r
  have h₃ := pow_le_pow_left₀ (by positivity) h₁ 2
  field_simp
  linarith

end Fan

end Grove

end Exciton
