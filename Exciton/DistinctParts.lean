module

public import Exciton.Parts

/-! Return to the low states in two steps forces both hops onto the same component pair. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Circuit

open Weak Virtual
open scoped ComplexOrder ComplexConjugate
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {A B C D P Q S : Mat I} {W : Matrix I J ℂ} {a b c d t : ℝ}
variable {E : Type} [Fintype E] {R V F : E → Mat I}
variable {N : E → Finset E} {Δ : ℕ} {T : Finset E} {e : E}
open scoped MatrixOrder
variable {P₀ H₀ : E → Mat I} {γ : ℝ}

namespace Parts
variable (h : Parts A H₀ P₀ V N Δ γ b)
include h

omit [Fintype E] in
theorem different {i j : E} (hne : i ≠ j) :
    keepAt P₀ (exchange h.generator V (first A h.generator V)) i j = 0 := by
  obtain ⟨S,hi,hj,hl,hr,hv,hjv⟩ := h.parity i j
  have hs : Flips S (h.generator i) := (h.well i).pivot_flips hi hv
  have hp : Commute S (1-P₀ j) :=
    (Commute.one_right _).sub_right ((h.well j).projection_commutes hj.symm).symm
  have hd : Commute S (first A h.generator V j) := by
    rw [h.leading]; exact (hp.mul_right (hjv hne)).mul_right hp
  have hv' := (hs.ad (hjv hne)).sandwich hl hr
  have hd' := (hs.ad hd).sandwich hl hr
  have ht : P₀ i * exchange h.generator V (first A h.generator V) i j * P₀ i = 0 := by
    rw [exchange,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_add,Matrix.add_mul,hv',hd',
      add_zero,smul_zero]
  let M := exchange h.generator V (first A h.generator V) i j
  change P₀ i * P₀ j * M * (P₀ i * P₀ j) = 0
  calc
    _ = P₀ j * (P₀ i * M * P₀ i) * P₀ j := by
      conv_lhs => lhs; lhs; rw [(h.cuts i j).eq]
      simp only [Matrix.mul_assoc]
    _ = 0 := by rw [show P₀ i * M * P₀ i = 0 from ht,Matrix.mul_zero,Matrix.zero_mul]

theorem compressed :
    restricted P₀ A h.generator V N = ∑ i, h.effective i := by
  unfold restricted
  apply sum_congr rfl
  intro j _
  rw [sum_eq_single_of_mem j (h.cover.here _),h.same]
  exact fun i _ hij => h.different hij

end Parts


end Circuit

end Exciton
