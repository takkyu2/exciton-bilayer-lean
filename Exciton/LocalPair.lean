module

public import Exciton.UnitState

/-! Every physical site has a strictly positive pair matrix element between successive canonical ground states. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Magnet

open Cold
open scoped ComplexOrder ComplexConjugate Kronecker
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {A B C D K : Mat I} {V : Mat J} {v : J → ℂ} {r : ℝ}
open Spread Weak
variable {X E : Type} [Fintype X] [DecidableEq X] [Fintype E] {m : ℕ}
    {g : Net X E} {U e : ℝ} {M : Mat (Fixed X m)} {x y z : X} {a b : Fixed X m}
variable {s t : Finset X} {c : Fixed X (m+1)} {σ : X → ℂ}

variable {L : Finset X}
variable {F T : Mat (Finset X)} {v' : Fock X → ℂ}

variable {N : Mat (Fixed X (m+1))} {P' : Mat (Fixed X (m+2))}

theorem trace_strict (h : A.PosDef) (k : B.PosSemidef) (hn : B ≠ 0) :
    0 < (A * B).trace := by
  let W := h.isHermitian.eigenvectorUnitary.val
  let d := fun i => (h.isHermitian.eigenvalues i:ℂ)
  have he : A = W * diagonal d * Wᴴ := h.isHermitian.spectral_theorem
  have hp := k.conjTranspose_mul_mul_same W
  have ht : (W * diagonal d * Wᴴ * B).trace = (diagonal d * (Wᴴ * B * W)).trace := by
    rw [Matrix.mul_assoc,Matrix.mul_assoc,trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have hs : (Wᴴ * B * W).trace = B.trace := by
    rw [trace_mul_cycle,show W * Wᴴ = 1 from
      Unitary.coe_mul_star_self h.isHermitian.eigenvectorUnitary,one_mul]
  have hz : (Wᴴ * B * W).trace ≠ 0 := by rw [hs,k.trace_eq_zero_iff.ne]; exact hn
  obtain ⟨i,hi,hi'⟩ := exists_ne_zero_of_sum_ne_zero hz
  have hd (i : I) : 0 < d i := by simpa [d,Complex.pos_iff] using h.eigenvalues_pos i
  rw [he,ht,trace]
  apply sum_pos'
  · intro j _
    rw [diag_apply,diagonal_mul]
    exact mul_nonneg (hd j).le hp.diag_nonneg
  refine ⟨i,hi,?_⟩
  rw [diag_apply,diagonal_mul]
  exact mul_pos (hd i) (lt_of_le_of_ne hp.diag_nonneg (Ne.symm hi'))

omit [DecidableEq I] [DecidableEq J] in
theorem sandwich_ne (h : A.PosDef) {R : Matrix J I ℂ} (hr : R ≠ 0) : R * A * Rᴴ ≠ 0 := by
  intro he
  have hz (w : J → ℂ) : Rᴴ *ᵥ w = 0 := by
    by_contra hn
    have ht := h.dotProduct_mulVec_pos hn
    rw [inner_shift,mulVec_mulVec,mulVec_mulVec,he,zero_mulVec,
      dotProduct_zero] at ht
    exact lt_irrefl _ ht
  have hh : Rᴴ = 0 := Matrix.mulVec_injective (funext fun w => (hz w).trans (zero_mulVec w).symm)
  exact hr (by simpa using congrArg Matrix.conjTranspose hh)

theorem inc_ne (hm : m < Fintype.card X) (x : X) : inc m x ≠ 0 := by
  obtain ⟨s,hsub,hs⟩ := exists_subset_card_eq (show m ≤ (univ.erase x).card by
    rw [card_erase_of_mem (mem_univ _),card_univ]; omega)
  have hx : x ∉ s := fun h => notMem_erase x univ (hsub h)
  let i : Fixed X (m+1) := ⟨insert x s,by rw [card_insert_of_notMem hx,hs]⟩
  let j : Fixed X m := ⟨s,hs⟩
  intro hz
  have ht : inc m x i j = 0 := by rw [hz]; rfl
  simp [i,j,inc,bit_apply,flipAt,hx] at ht
  have hh := jw_sq x (insert x s)
  simp [ht] at hh

def localPair (M : Mat (Fixed X m)) (N : Mat (Fixed X (m+1))) (x : X) :=
  star (flat N) ⬝ᵥ pair m x *ᵥ flat M

theorem inc_real (m : ℕ) (x : X) (s : Fixed X (m+1)) (t : Fixed X m) :
    conj (inc m x s t) = inc m x s t := by
  simp only [inc,submatrix_apply,bit_apply]
  split <;> simp

theorem pair_flat (M : Mat (Fixed X m)) (x : X) :
    pair m x *ᵥ flat M = flat (inc m x * M * (inc m x)ᴴ) := by
  funext ⟨i,j⟩
  simp only [pair,flat,mulVec,dotProduct,Fintype.sum_prod_type,kroneckerMap_apply,
    Matrix.mul_apply,conjTranspose_apply,Complex.star_def,Finset.sum_mul,inc_real]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem localPair_pos (hm : m < Fintype.card X) (hc : M.PosDef) (hd : N.PosDef) (x : X) :
    0 < localPair M N x := by
  rw [localPair,pair_flat,flat_product,hd.isHermitian.eq]
  exact trace_strict hd (hc.posSemidef.mul_mul_conjTranspose_same _) (sandwich_ne hc (inc_ne hm x))

end Magnet

end Exciton
