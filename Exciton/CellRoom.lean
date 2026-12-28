module

public import Exciton.CellCopies

/-! A real filling interval gives a uniform extensive margin for the exact integer counts. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Tile

open Torus Magnet Cold Embed
open scoped ComplexOrder ComplexConjugate
variable {ι T : Type} [DecidableEq ι] [Fintype ι] [DecidableEq T] [Fintype T]
    {P N : ι → ℕ} [∀ i, NeZero (P i)] [∀ i, NeZero (N i)]
    {U h t : ℝ} {m n r k l p : ℕ} (D : Layout T (Point P) U)

variable {ω : ℝ}

omit [DecidableEq T] in
theorem room (hw : (D.first : ℝ) < ω * Fintype.card (Point P)) :
    ∃ p : ℕ, ∀ (N : ι → ℕ) [∀ i, NeZero (N i)] (m : ℕ),
      ω * Fintype.card (Box P N) ≤ (m : ℝ) →
      (m : ℝ) ≤ (1-ω) * Fintype.card (Box P N) → (stack D N).margin m p := by
  have he := sub_pos.mpr hw
  obtain ⟨p,hp⟩ := exists_nat_gt ((Fintype.card T:ℝ) / (ω * Fintype.card (Point P) - D.first))
  have ht := (div_lt_iff₀ he).mp hp
  refine ⟨p,?_⟩
  intro N _ m hl hr
  rw [Layout.margin,first,last,Fintype.card_prod]
  rw [size,Nat.cast_mul] at hl hr
  have hc : (D.first:ℝ) + D.last = Fintype.card (Point P) := by exact_mod_cast complement D
  have ho := mul_le_mul_of_nonneg_right ht.le (Nat.cast_nonneg (α:=ℝ) (Fintype.card (Point N)))
  have left : Fintype.card T * Fintype.card (Point N) + p * (Fintype.card (Point N)*D.first) ≤ p*m := by
    suffices h : (Fintype.card T:ℝ) * Fintype.card (Point N) +
        p * ((Fintype.card (Point N):ℝ)*D.first) ≤ (p:ℝ)*m by exact_mod_cast h
    linarith only [ho, mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) p)]
  have right : Fintype.card T * Fintype.card (Point N) + p*m ≤ p*(Fintype.card (Point N)*D.last) := by
    suffices h : (Fintype.card T:ℝ) * Fintype.card (Point N) +
        (p:ℝ)*m ≤ p*((Fintype.card (Point N):ℝ)*D.last) by exact_mod_cast h
    linarith only [ho, mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α:=ℝ) p),
      congrArg (fun z => p * (Fintype.card (Point N):ℝ) * z) hc]
  rw [Nat.mul_sub,Nat.mul_sub]
  omega


end Tile

end Exciton
