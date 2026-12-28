module

public import Exciton.ComponentRest

/-! Any nonzero contact matrix gives a strictly positive pairing between adjacent sector products. -/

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
  {m n : ℕ} {U : ℝ} {M : Mat (Fixed X m)} {P : Mat (Fixed Y n)}
  {N : Mat (Fixed X (m+1))} {Q : Mat (Fixed Y (n+1))}

variable {C : Matrix X Y ℂ}

theorem inc_at {x : X} (hm : m < Fintype.card X) :
    ∃ i j, inc m x i j ≠ 0 ∧ ∀ y, y ≠ x → inc m y i j = 0 := by
  obtain ⟨i,j,hij⟩ : ∃ i j, inc m x i j ≠ 0 := by
    by_contra! hn
    exact inc_ne hm x (Matrix.ext hn)
  refine ⟨i,j,hij,fun y hy => ?_⟩
  by_contra hn
  obtain ⟨hx,hj,_⟩ := inc_support hij
  obtain ⟨_,hk,_⟩ := inc_support hn
  have hh : x ∈ j.val := hk.symm ▸ (mem_erase.mpr ⟨hy.symm,hx⟩ : x ∈ i.val.erase y)
  rw [hj] at hh
  exact notMem_erase _ _ hh

def transfer (m n : ℕ) (C : Matrix X Y ℂ) :
    Matrix (Duo X Y (m+1) n) (Duo X Y m (n+1)) ℂ :=
  ∑ x, ∑ y, C x y • (inc m x ⊗ₖ (inc n y)ᴴ)

theorem transfer_ne (hm : m < Fintype.card X) (hn : n < Fintype.card Y)
    (hc : C ≠ 0) : transfer m n C ≠ 0 := by
  obtain ⟨x,y,hxy⟩ : ∃ x y, C x y ≠ 0 := by
    by_contra! hx; exact hc (Matrix.ext hx)
  obtain ⟨i,j,hi,hj⟩ := inc_at (x := x) hm
  obtain ⟨a,b,ha,hb⟩ := inc_at (x := y) hn
  intro he
  have hz : transfer m n C (i,b) (j,a) = 0 := by rw [he]; rfl
  simp only [transfer,Matrix.sum_apply,Matrix.smul_apply,kroneckerMap_apply,conjTranspose_apply,
    smul_eq_mul] at hz
  rw [sum_eq_single x, sum_eq_single y] at hz
  · exact (mul_ne_zero hxy (mul_ne_zero hi (by simpa using ha))) hz
  · intro z _ h; simp [hb _ h]
  · simp
  · intro z _ h; simp [hj _ h]
  simp

def exchange (g : Net X E) (f : Net Y R) (U : ℝ) (M : Mat (Fixed X m))
    (Q : Mat (Fixed Y (n+1))) (N : Mat (Fixed X (m+1))) (P : Mat (Fixed Y n))
    (C : Matrix X Y ℂ) :=
  coefficient (pairPart g f (m+1) n U) (pairPart g f m (n+1) U)
    (pairProbe X Y (m+1) n) (pairProbe X Y m (n+1)) U (N ⊗ₖ P) (M ⊗ₖ Q) (transfer m n C)

theorem exchange_pos (hg : Proper g) (hf : Proper f) (hu : 0 < U)
    (hm : UnitState g U M) (hq : UnitState f U Q)
    (hn : UnitState g U N) (hp : UnitState f U P) (hc : C ≠ 0) :
    0 < exchange g f U M Q N P C := by
  have hx : m < Fintype.card X := by
    by_contra! h
    have he : IsEmpty (Fixed X (m+1)) :=
      ⟨fun i => by have := i.property; have := card_le_univ i.val; omega⟩
    exact hn.nonzero (by ext i; exact isEmptyElim i)
  have hy : n < Fintype.card Y := by
    by_contra! h
    have he : IsEmpty (Fixed Y (n+1)) :=
      ⟨fun i => by have := i.property; have := card_le_univ i.val; omega⟩
    exact hq.nonzero (by ext i; exact isEmptyElim i)
  exact (pair_recognizes X Y m n).sign (pair_rest hg hf hn hp) (pair_rest hg hf hm hq)
    hu (transfer_ne hx hy hc)


end Virtual

end Exciton
