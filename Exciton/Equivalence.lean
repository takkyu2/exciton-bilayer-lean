module

public import Exciton.FockBasis

/-! Unitary equivalence for a complete set of fermionic modes. -/

@[expose] public section
noncomputable section
open Finset Matrix
open scoped ComplexConjugate Kronecker
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Orbital

open scoped ComplexOrder
variable {M J : Type} [Fintype M] [DecidableEq M] [Fintype J] [DecidableEq J]
    {c : M → Bool → Mat J} {x y : M} {s : Finset M}

theorem commutant_off {A : Mat (Finset M)} (hA : ∀ x p, A * bit x p = bit x p * A)
    {s t : Finset M} (hst : s ≠ t) : A s t = 0 := by
  by_contra hn
  apply hst
  ext x
  have h : A * (bit x true * bit x false) = bit x true * bit x false * A := by
    rw [← Matrix.mul_assoc,hA,Matrix.mul_assoc,hA,Matrix.mul_assoc]
  have he := congrArg (fun B => B s t) h
  simp only [show bit x true * bit x false =
      diagonal (fun u => if x ∈ u then (1:ℂ) else 0) by simpa using bit_number x true,
    Matrix.diagonal_mul,Matrix.mul_diagonal] at he
  by_cases hs : x ∈ s <;> by_cases ht : x ∈ t <;> simp_all

theorem commutant_scalar {A : Mat (Finset M)} (hA : ∀ x p, A * bit x p = bit x p * A) :
    A = (A ∅ ∅) • (1 : Mat (Finset M)) := by
  have h (s : Finset M) : A s s = A ∅ ∅ := by
    induction s using Finset.induction_on with
    | empty => rfl
    | @insert x s hx ih =>
      have he := congrArg (fun B => B (insert x s) s) (hA x true)
      have hj : jw x s ≠ 0 := fun h => by simpa [h] using jw_sq x s
      have hi : jw x (insert x s) = jw x s := by simp [jw_insert hx]
      simp only [bit_right,bit_mul_apply,decide_eq_true_iff,mem_insert_self,ite_true,
        Bool.not_true,hx,flipAt,ite_false,hi,
        erase_insert hx] at he
      exact (mul_left_cancel₀ hj he).trans ih
  ext s t
  by_cases he : s = t
  · subst t
    simp [h]
  simp [he,commutant_off hA he]

theorem Canonical.unitary [Nonempty J] (h : Canonical c)
    (hd : Fintype.card J = Fintype.card (Finset M)) :
    ∃ V : Matrix J (Finset M) ℂ, Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧
      ∀ x p, c x p * V = V * bit x p := by
  obtain ⟨V,hv,hc⟩ := h.intertwiner
  have he (x : M) (p : Bool) : Vᴴ * c x p = bit x p * Vᴴ := by
    simpa only [conjTranspose_mul,h.adj,bit_adj,Bool.not_not] using
      congrArg Matrix.conjTranspose (hc x (!p))
  have hs := commutant_scalar (A := Vᴴ * V) (fun x p => by
    rw [Matrix.mul_assoc,← hc,← Matrix.mul_assoc,he,Matrix.mul_assoc])
  let d := (Vᴴ * V) ∅ ∅
  change Vᴴ * V = d • (1 : Mat (Finset M)) at hs
  have hd₀ : d ≠ 0 := by
    intro hn
    rw [hn,zero_smul] at hs
    exact hv (Matrix.conjTranspose_mul_self_eq_zero.mp hs)
  have hd₁ : 0 ≤ d := (Matrix.posSemidef_conjTranspose_mul_self V).diag_nonneg
  have hd₂ : (d.re:ℂ) = d := Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr hd₁.2.symm)
  have hp : 0 < d.re := (Complex.pos_iff.mp (lt_of_le_of_ne hd₁ (Ne.symm hd₀))).1
  let t : ℂ := (((Real.sqrt d.re)⁻¹:ℝ) : ℂ)
  have ht : star t * t * d = 1 := by
    rw [show star t = t by simp [t]]
    unfold t
    rw [← Complex.ofReal_mul,← mul_inv,← pow_two,Real.sq_sqrt hp.le,Complex.ofReal_inv,hd₂,
      inv_mul_cancel₀ hd₀]
  have hU : (t • V)ᴴ * (t • V) = 1 := by
    rw [conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,hs,smul_smul,ht,one_smul]
  refine ⟨t • V,hU,(Matrix.mul_eq_one_comm_of_card_eq _ _ _ hd).mpr hU,?_⟩
  exact fun x p => by rw [Matrix.mul_smul,hc,Matrix.smul_mul]

theorem equivalent {K : Type} [Fintype K] [DecidableEq K] [Nonempty J] [Nonempty K]
    {b : M → Bool → Mat K} (hc : Canonical c) (hb : Canonical b)
    (hj : Fintype.card J = Fintype.card (Finset M)) (hk : Fintype.card K = Fintype.card (Finset M)) :
    ∃ U : Matrix J K ℂ, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ ∀ x p, c x p * U = U * b x p := by
  obtain ⟨V,hv,hv',hv₁⟩ := hc.unitary hj
  obtain ⟨W,hw,hw',hw₁⟩ := hb.unitary hk
  refine ⟨V * Wᴴ,?_,?_,?_⟩
  · rw [conjTranspose_mul,conjTranspose_conjTranspose,← Matrix.mul_assoc,
      Matrix.mul_assoc _ Vᴴ, hv,Matrix.mul_one,hw']
  · rw [conjTranspose_mul,conjTranspose_conjTranspose,← Matrix.mul_assoc,
      Matrix.mul_assoc _ Wᴴ, hw,Matrix.mul_one,hv']
  intro x p
  have he : Wᴴ * b x p = bit x p * Wᴴ := by
    simpa only [conjTranspose_mul,hb.adj,bit_adj,Bool.not_not] using
      congrArg Matrix.conjTranspose (hw₁ x (!p))
  rw [← Matrix.mul_assoc,hv₁,Matrix.mul_assoc,Matrix.mul_assoc,he]

end Orbital
end Exciton
