module

public import Exciton.PoleLaw

/-! Two variational tests for diagonal entries of the one-body zero-mode projector. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Fermi

open Cold Weak Magnet Virtual Circuit
open scoped ComplexOrder ComplexConjugate MatrixOrder Kronecker
variable {X I J E : Type} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype E] {g : Net X E} {L : Finset X}
    {x y z : X} {U t b γ a : ℝ} {A B C P : Mat I} {K M N : Mat (Finset X)} {H : Mat (Fock X)}

open Thermal
variable {m n k : ℕ} {D : Mat (Fock X)}

variable {Y R : Type} [Fintype Y] [DecidableEq Y] [Fintype R]
    {f : Net Y R} {O' : Finset Y} {C B' : Matrix X Y ℂ} {Q : Mat (Both X Y)}

variable {B₀ C₀ : Matrix X Y ℂ} {r s : ℝ}


def score (v : X → ℂ) := ∑ x, ‖v x‖^2

omit [DecidableEq X] in
theorem score_bound (u v : X → ℂ) : ‖∑ x, u x * v x‖^2 ≤ score u * score v := by
  apply le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le ..) 2)
  simp only [norm_mul,score]
  exact Finset.sum_mul_sq_le_sq_mul_sq ..

theorem test_vector (g : Net X E) (x : X) {v : X → ℂ} (hv : hopping g *ᵥ v = 0) :
    ‖v x‖^2 ≤ weightAt g x * score v := by
  have he : ∑ i, zeroBand g x i * v i = v x := congrFun (null_apply (hopping_adj g) hv) x
  rw [weight_row]
  simpa only [he,score] using score_bound (zeroBand g x) v

theorem test_lower (g : Net X E) (x : X) {v : X → ℂ}
    (hv : hopping g *ᵥ v = 0) (hx : ‖v x‖ = 1) (ht : score v ≤ a) (ha : 0 < a) :
    1 / a ≤ weightAt g x := by
  have he := (test_vector g x hv).trans (mul_le_mul_of_nonneg_left ht (weight_ge g x))
  rw [hx,one_pow] at he
  exact (div_le_iff₀ ha).mpr he

theorem zero_score (g : Net X E) (x : X) :
    score ((zeroBand g).col x) = weightAt g x := by
  have he (i : X) : ‖zeroBand g i x‖ = ‖zeroBand g x i‖ := by
    have h : star (zeroBand g i x) = zeroBand g x i := congrArg (fun A => A x i) (zero_cut g).adj.eq
    rw [← h,norm_star]
  simp only [score,col,transpose_apply,weight_row,he]

theorem test_upper (g : Net X E) (x : X) (ha : 0 ≤ a)
    (hh : ∀ v, hopping g *ᵥ v = 0 → ‖v x‖^2 ≤ a * score v) :
    weightAt g x ≤ a := by
  have ht : hopping g *ᵥ (zeroBand g).col x = 0 := by
    funext i
    exact congrArg (fun M => M i x) (null_eq (hopping_adj g))
  have he := hh _ ht
  rw [zero_score,col,transpose_apply,weight_entry,Complex.norm_real,
    Real.norm_of_nonneg (weight_ge g x)] at he
  nlinarith

end Fermi

end Exciton
