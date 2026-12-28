module

public import Exciton.ShipRules

/-! Normalized trace factorization against the commutant of one local full algebra. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Embed

open Cold Weak Virtual Magnet Circuit
open scoped ComplexOrder ComplexConjugate Kronecker
variable {X Y Z E R : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [Fintype E] [Fintype R]
    {p : X → Z} {q : Y → Z} {x x' : X} {y y' : Y} {z z' : Z}
    {g : Net X E} {f : Net Y R} {m n : ℕ} {U γ : ℝ}
    {L : Finset X} {O' : Finset Y} {C : Matrix X Y ℂ}
variable {e : X ⊕ Y ≃ Z} {M : Change X Y Z}

variable {δ θ : ℝ} {N : Major X Y} {s : X ⊕ Y → Z}
variable {V W S T : View X Z} {A : Mat (Fock X)} {B : Mat (Fock Z)}

theorem full_diagonal {J : Type} [Fintype J] [DecidableEq J] :
    ∑ i : J, Matrix.single i i (1:ℂ) = 1 := by
  ext i j
  simp [Matrix.sum_apply,Matrix.single_apply,ite_and,Matrix.one_apply]

theorem sum_contractions {J : Type} [Fintype J] [DecidableEq J] (A : Mat J) :
    ∑ i, ∑ j, Matrix.single i j (1:ℂ) * A * Matrix.single j i 1 = A.trace • 1 := by
  have hh (i j : J) : Matrix.single i j (1:ℂ) * A * Matrix.single j i 1 =
      A j j • Matrix.single i i (1:ℂ) := by
    ext k l
    simp [Matrix.mul_apply,Matrix.single_apply,ite_and,ite_mul,mul_ite,eq_comm]
    split_ifs <;> simp_all
  simp_rw [hh,← Finset.sum_smul,← Finset.smul_sum,full_diagonal]
  rfl

theorem exchange_trace (hp : Function.Injective p)
    (hc : ∀ D, Commute (ship hp D) B) (D H : Mat (Fock X)) :
    (ship hp (D*A*H)*B).trace = (ship hp (H*D)*(ship hp A*B)).trace := by
  rw [ship_mul,ship_mul,ship_mul,Matrix.mul_assoc _ (ship hp H),(hc H).eq,
    ← Matrix.mul_assoc,Matrix.trace_mul_comm _ (ship hp H)]
  simp only [Matrix.mul_assoc]

theorem trace_factor (hp : Function.Injective p) (hc : ∀ D, Commute (ship hp D) B)
    (A : Mat (Fock X)) :
    (Fintype.card (Fock X) : ℂ) * (ship hp A * B).trace = A.trace * B.trace := by
  have hh := sum_congr (s₁:=univ) rfl fun i _ => sum_congr (s₁:=univ) rfl fun j _ =>
    exchange_trace (A:=A) hp hc (Matrix.single i j 1) (Matrix.single j i 1)
  simp only [Matrix.single_mul_single_same,one_mul,← trace_sum,← Matrix.sum_mul,
    ← ship_sum,full_diagonal,sum_contractions,ship_smul,ship_one,Matrix.smul_mul,
    trace_smul,sum_const,card_univ] at hh
  simpa only [nsmul_eq_mul,smul_eq_mul] using hh.symm


end Embed

end Exciton
