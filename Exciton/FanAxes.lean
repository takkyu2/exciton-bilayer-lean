module

public import Exciton.FanExchange

/-! The two transverse arms and the remaining main arms, in dimension two or three. -/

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

variable {ι : Type} [DecidableEq ι] [Fintype ι] {x y : ι} (h : x ≠ y)
def axes (h : x ≠ y) : Fan (ι × Bool) where
  base i := if i.1 = y then some (x,i.2) else none
  main := by
    rintro ⟨i,u⟩ ⟨j,v⟩ he
    by_cases hc : i = y
    · simp [hc] at he
      rw [← he.1]
      simp [h]
    simp [hc] at he

include h in
omit [Fintype ι] in
theorem main_x : ∃ i, (axes h).base i = none := ⟨(x,true),by simp [axes,h]⟩

omit [DecidableEq ι] in
theorem arm_le (hd : Fintype.card ι ≤ 3) : Fintype.card (ι × Bool) ≤ 6 := by
  simp
  omega

set_option synthInstance.maxSize 512 in
include h in
theorem charge (ht : 0 < t) (hs : 8 ≤ s) (hd : Fintype.card ι ≤ 3) :
    let T := Shaft (ι × Bool) s r
    let K := Bud (ι × Bool) r
    ∃ δ : ℝ, 0 < δ ∧ ∀ U : ℝ, 0 < U → U ≤ δ →
      ∀ m n k : ℕ, Fintype.card T ≤ m → m ≤ Fintype.card T + 1 + Fintype.card K →
        n ≤ Fintype.card (Node T K) → k ≤ Fintype.card (Node T K) →
        (U/(32*s)) * |(n:ℝ)-k| ≤ centeredCost (((axes h).tree s r).net t) m n k U := by
  have hp : (0:ℝ) < s := by exact_mod_cast NeZero.pos s
  simpa only [← mul_assoc,show (4:ℝ)*8 = 32 by norm_num] using
    ((axes h).blocks s r).charge ht (by positivity) ((axes h).short hs (arm_le hd))

include h in
theorem rates (ht : 0 < t) (hs : 8 ≤ s) (hd : Fintype.card ι ≤ 3) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ U : ℝ, ∀ hu : 0 < U, U ≤ δ → (axes h).Exchange s r ht hu :=
  (axes h).same_U hs (arm_le hd) (main_x h) ht

end Fan

end Grove

end Exciton
