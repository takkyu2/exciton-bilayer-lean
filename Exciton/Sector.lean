module

public import Exciton.CAR

/-! Physical occupations, both canonical numbers and the neutral four-point function. -/

@[expose] public section
noncomputable section
open Finset Matrix
open scoped ComplexConjugate Kronecker
namespace Exciton

set_option backward.isDefEq.respectTransparency false
variable {X : Type} [Fintype X] [DecidableEq X] {m : ℕ}

omit [DecidableEq X] in
theorem fixed_nonempty (hm : m ≤ Fintype.card X) : Nonempty (Fixed X m) := by
  obtain ⟨s,_,h⟩ := exists_subset_card_eq (show m ≤ (univ : Finset X).card by simpa using hm)
  exact ⟨s,h⟩

def singleHop (x y : X) := bit x true * bit y false

def O (m : ℕ) (x y : X) : Mat (Fixed X m) :=
  (singleHop x y).submatrix Subtype.val Subtype.val

@[simp] theorem singleHop_adj (x y : X) : (singleHop x y)ᴴ = singleHop y x := by
  simp [singleHop]

@[simp] theorem O_adj (m : ℕ) (x y : X) : (O m x y)ᴴ = O m y x := by
  simp [O,conjTranspose_submatrix]

theorem singleHop_apply (x y : X) (s r : Finset X) :
    singleHop x y s r = if x ∈ s ∧ y ∉ flipAt x s ∧ r = flipAt y (flipAt x s)
      then jw x s * jw y (flipAt x s) else 0 := by
  simp [singleHop,bit_mul_apply,bit_apply,ite_and,mul_ite]

theorem singleHop_support {x y : X} {s r : Finset X} (h : singleHop x y s r ≠ 0) :
    x ∈ s ∧ y ∉ s.erase x ∧ r = insert y (s.erase x) := by
  rw [singleHop_apply] at h
  split_ifs at h with he
  · obtain ⟨hx,hy,rfl⟩ := he
    simp only [flipAt,ite_eq_left hx] at hy ⊢
    exact ⟨hx,hy,ite_eq_right hy⟩
  · exact (h rfl).elim

theorem singleHop_preserves {x y : X} {s r : Finset X} (h : singleHop x y s r ≠ 0) :
    s.card = r.card := by
  obtain ⟨hx,hy,rfl⟩ := singleHop_support h
  rw [card_insert_of_notMem hy,card_erase_add_one hx]

@[simp] theorem O_conj (m : ℕ) (x y : X) (s r : Fixed X m) :
    conj (O m x y s r) = O m x y s r := by
  simp only [O,submatrix_apply,singleHop_apply]
  split <;> simp

theorem singleHop_diag (x : X) :
    singleHop x x = diagonal fun s => if x ∈ s then (1:ℂ) else 0 := by
  simpa [singleHop] using bit_number x true

theorem O_diag (m : ℕ) (x : X) :
    O m x x = diagonal fun s => if x ∈ s.val then (1:ℂ) else 0 := by
  ext s r
  simp [O,singleHop_diag,diagonal_apply,Subtype.val_inj]

@[simp] theorem hop_false (x y : X) : hop x y false = singleHop x y ⊗ₖ 1 := by
  simp only [hop,create,ite_false,Bool.false_eq_true,destroy_false,
    ← mul_kronecker_mul,mul_one,singleHop]

theorem hop_true (x y : X) :
    hop x y true = 1 ⊗ₖ ((if x = y then 1 else 0) - singleHop y x) := by
  simp only [hop,create,ite_true,destroy_true,← mul_kronecker_mul,parity_sq]
  congr 1
  rw [eq_sub_iff_add_eq]
  by_cases h : x = y
  · subst y; rw [ite_eq_left rfl]; exact bit_unit x false
  · rw [ite_eq_right h]
    exact bit_cross h _ _

@[simp] theorem hop_diag_true (x : X) :
    hop x x true = 1 ⊗ₖ (1 - singleHop x x) := by rw [hop_true,ite_eq_left rfl]

theorem exciton_product (x y : X) :
    exciton x * (exciton y)ᴴ = singleHop x y ⊗ₖ singleHop x y := by
  simp only [exciton,create,ite_false,Bool.false_eq_true,destroy_true,
    ← mul_kronecker_mul,one_mul,conjTranspose_kronecker,conjTranspose_mul,
    bit_adj, Bool.not_true,parity_adj,singleHop]
  rw [← mul_assoc, mul_assoc _ (parity X) (parity X),parity_sq,mul_one]

omit [Fintype X] [DecidableEq X] in
@[simp] theorem block_kron (m : ℕ) (A B : Mat (Finset X)) :
    block m (A ⊗ₖ B) =
      A.submatrix (fun s : Fixed X m => s.val) (fun s : Fixed X m => s.val) ⊗ₖ
      B.submatrix (fun s : Fixed X m => s.val) (fun s : Fixed X m => s.val) := rfl

omit [Fintype X] in
@[simp] theorem sub_one (m : ℕ) :
    (1 : Mat (Finset X)).submatrix (fun s : Fixed X m => s.val) (fun s : Fixed X m => s.val) = 1 := by
  ext i j
  simp [Matrix.one_apply,Subtype.val_inj]

@[simp] theorem block_exciton (m : ℕ) (x y : X) :
    block m (exciton x * (exciton y)ᴴ) = O m x y ⊗ₖ O m x y := by
  rw [exciton_product]; rfl

theorem block_exciton_zero (m : ℕ) (x : X) : block m (exciton x) = 0 := by
  ext s r
  simp only [exciton,create,ite_false,Bool.false_eq_true,destroy_true,
    ← mul_kronecker_mul,one_mul,block_kron,submatrix_apply,kroneckerMap_apply,
    bit_apply,Matrix.zero_apply]
  split_ifs with h
  · have h1 : x ∈ s.2.val := of_decide_eq_true h.1
    have h2 : r.2.val = s.2.val.erase x := by rw [h.2,flipAt,ite_eq_left h1]
    have hc := card_erase_add_one h1
    rw [← h2,s.2.property,r.2.property] at hc
    omega
  · simp

theorem number_sum (m : ℕ) : (∑ x : X, O m x x) = (m:ℂ) • (1 : Mat (Fixed X m)) := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [Matrix.sum_apply,O_diag,i.property]
  · simp [Matrix.sum_apply,O_diag,h]

section
omit [Fintype X] [DecidableEq X]

theorem block_add (m : ℕ) (A B : Mat (Fock X)) :
    block m (A + B) = block m A + block m B := rfl
theorem block_sum {ι : Type} (m : ℕ) (s : Finset ι) (A : ι → Mat (Fock X)) :
    block m (∑ i ∈ s, A i) = ∑ i ∈ s, block m (A i) := by
  ext i j
  simp [block,Matrix.sum_apply]
theorem block_smul {𝕜 : Type} [SMul 𝕜 ℂ] (m : ℕ) (a : 𝕜) (A : Mat (Fock X)) :
    block m (a • A) = a • block m A := rfl
theorem block_adj (m : ℕ) (A : Mat (Fock X)) : block m Aᴴ = (block m A)ᴴ := rfl

theorem kron_sum_left {ι α γ : Type} (s : Finset ι) (A : ι → Mat α) (B : Mat γ) :
    (∑ i ∈ s, A i) ⊗ₖ B = ∑ i ∈ s, A i ⊗ₖ B := by
  ext i j
  simp [kroneckerMap_apply,Matrix.sum_apply,sum_mul]

theorem kron_sum_right {ι α γ : Type} (s : Finset ι) (A : Mat α) (B : ι → Mat γ) :
    A ⊗ₖ (∑ i ∈ s, B i) = ∑ i ∈ s, A ⊗ₖ B i := by
  ext i j
  simp [kroneckerMap_apply,Matrix.sum_apply,mul_sum]

theorem kron_sub_right {α γ : Type} (A : Mat α) (B C : Mat γ) :
    A ⊗ₖ (B - C) = A ⊗ₖ B - A ⊗ₖ C := by
  ext i j; exact mul_sub _ _ _

end

theorem particle_numbers (m : ℕ) :
    block m (∑ x : X, hop x x false) = (m:ℂ) • (1 : Mat (Sector X m)) ∧
    block m (∑ x : X, hop x x true) =
      ((Fintype.card X:ℂ) - m) • (1 : Mat (Sector X m)) := by
  constructor
  · simp only [block_sum,hop_false,block_kron,sub_one]
    rw [← kron_sum_left]
    change (∑ x : X, O m x x) ⊗ₖ (1 : Mat (Fixed X m)) = _
    rw [number_sum,smul_kronecker,one_kronecker_one]
  · simp only [block_sum,hop_diag_true,block_kron,sub_one,submatrix_sub,Pi.sub_apply]
    rw [← kron_sum_right]
    change (1 : Mat (Fixed X m)) ⊗ₖ (∑ x : X, (1 - O m x x)) = _
    rw [sum_sub_distrib,number_sum,sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℂ,
      ← sub_smul,kronecker_smul,one_kronecker_one]

theorem block_interaction (m : ℕ) :
    block m (∑ x : X, hop x x false * hop x x true) =
      (m : ℂ) • (1 : Mat (Sector X m)) - ∑ x : X, O m x x ⊗ₖ O m x x := by
  simp only [block_sum,hop_false,hop_diag_true,← mul_kronecker_mul,one_mul,mul_one,
    block_kron,submatrix_sub,Pi.sub_apply,sub_one]
  simp only [kron_sub_right,sum_sub_distrib]
  rw [← kron_sum_left]
  change (∑ x : X, O m x x) ⊗ₖ (1 : Mat (Fixed X m)) - _ = _
  rw [number_sum,smul_kronecker,one_kronecker_one]
  rfl

end Exciton
