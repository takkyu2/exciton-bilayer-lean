module

public import Exciton.DeskTensor

/-! A single entry of a tensor product with one or two specified nonscalar legs. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Desk

open Cold Embed
open scoped ComplexOrder ComplexConjugate Kronecker MatrixOrder
variable {I : Type} [Fintype I] [DecidableEq I] {X : I → Type}
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {a b i j : I}
    {A B : (i : I) → Mat (X i)}

def localize (X : I → Type) [∀ i, DecidableEq (X i)] (i : I) (A : Mat (X i)) :
    (j : I) → Mat (X j) := Function.update (fun j => (1 : Mat (X j))) i A

def insertAt (X : I → Type) [∀ i, DecidableEq (X i)] (i : I) (A : Mat (X i)) :=
  tensor (localize X i A)

def Except (i : I) (p q : Word X) := ∀ j, j ≠ i → p j=q j
def ExceptTwo (i j : I) (p q : Word X) := ∀ k, k ≠ i → k ≠ j → p k=q k

open Classical in
omit [(i : I) → Fintype (X i)] in
theorem insert_apply (i : I) (M : Mat (X i)) (p q : Word X) :
    insertAt X i M p q = if Except i p q then M (p i) (q i) else 0 := by
  classical
  rw [insertAt,tensor_at]
  split
  next he =>
    rw [prod_eq_single i]
    · simp [localize]
    · intro j _ hj
      simp [localize,hj,he j hj]
    simp
  next he =>
    unfold Except at he
    push Not at he
    obtain ⟨j,hj,hh⟩ := he
    exact prod_eq_zero (mem_univ j) (by simp [localize,hj,hh])

open Classical in
theorem double_apply (h : i ≠ j) (M : Mat (X i)) (L : Mat (X j)) (p q : Word X) :
    (insertAt X i M * insertAt X j L) p q =
    if ExceptTwo i j p q then M (p i) (q i) * L (p j) (q j) else 0 := by
  classical
  rw [insertAt,insertAt,tensor_mul,tensor_at]
  split
  next he =>
    rw [← mul_prod_erase _ _ (mem_univ i),prod_eq_single j]
    · simp [localize,h,h.symm]
    · intro k hk hk'
      have hi := (mem_erase.mp hk).1
      simp [localize,hi,hk',he k hi hk']
    simp [h.symm]
  next he =>
    unfold ExceptTwo at he
    push Not at he
    obtain ⟨k,hk,hl,hh⟩ := he
    exact prod_eq_zero (mem_univ k) (by simp [localize,hk,hl,hh])

end Desk

end Exciton
