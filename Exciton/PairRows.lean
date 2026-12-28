module

public import Exciton.TwoRead
public import Exciton.ShipRules

/-! Slice identities for both layers and arbitrary spectator configurations. -/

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
variable {K K' : Change X Y Z} {D : Mat (Fock Y)}
variable {F : Matrix (Both X Y) (Fock Z) ℂ}

def rightSlice (F : Matrix (Both X Y) (Fock Z) ℂ) (s : Fock X) :
    Matrix (Fock Y) (Fock Z) ℂ := Matrix.of fun i j => F ((shuffle X Y).symm (s,i)) j

omit [Fintype Z] [DecidableEq Z] in
theorem pair_left_rows (K K' : Change X Y Z) (s : Fock Y) :
    (slice X s)ᴴ * channel K K' = channel (takeRow K s.1) (takeRow K' s.2) := by
  ext i j
  simp [slice,Matrix.mul_apply,channel,takeRow,shuffle,ite_mul]

omit [Fintype Z] [DecidableEq Z] [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem pair_right_rows (K K' : Change X Y Z) (s : Fock X) :
    rightSlice (channel K K') s = channel (later K s.1) (later K' s.2) := rfl

theorem to_first (h : TwoRead p q K) (k : TwoRead p q K') (ha : Delivers p A B) :
    Through (channel K K') (pad Y A) B := by
  have he (s : Fock Y) : Through ((slice X s)ᴴ * channel K K') A B := by
    rw [pair_left_rows]
    exact ha _ _ (h.early _) (k.early _)
  have hs (s : Fock Y) := in_order (slice_pad A s) (he s)
  unfold Through at hs
  have ht := sum_congr (s₁:=univ) rfl fun s _ => hs s
  simp_rw [← Matrix.mul_assoc (slice X _)] at ht
  simp only [← Matrix.mul_sum,← Matrix.sum_mul,slice_full,Matrix.one_mul] at ht
  exact ht

omit [Fintype Z] [DecidableEq Z] [DecidableEq X] [DecidableEq Y] in
theorem lace_eval (s : Fock X) :
    rightSlice (lace A D * F) s = ∑ r : Fock X, A s r • (D * rightSlice F r) := by
  ext i j
  rw [rightSlice,of_apply,Matrix.mul_apply,← (shuffle X Y).symm.sum_comp,Fintype.sum_prod_type]
  simp only [lace,submatrix_apply,Equiv.apply_symm_apply,kroneckerMap_apply,Matrix.sum_apply,
    Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,rightSlice,of_apply,Finset.mul_sum,mul_assoc]

omit [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [Fintype X] [Fintype Y] in
theorem right_mul (s : Fock X) : rightSlice (F * B) s = rightSlice F s * B := rfl


end Embed

end Exciton
