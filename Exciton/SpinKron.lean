module

public import Exciton.SpinGap

/-! The lower bound survives tensor addition and reordering of modes. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Virtual

open Magnet Cold Weak
open scoped ComplexOrder ComplexConjugate Kronecker
variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]
    {A B C P Q R S : Mat I} {D : Mat J} {W : Matrix I J ℂ} {G : Mat K}
    {Y : Matrix K L ℂ} {γ ρ : ℝ}

omit [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K] in
theorem kron_sub_left (A B : Mat I) (C : Mat K) : (A - B) ⊗ₖ C = A ⊗ₖ C - B ⊗ₖ C := by
  ext; exact sub_mul ..

theorem Gapped.tensor (h : Gapped A W γ) (k : Gapped G Y ρ) :
    Gapped (tandem A G) (W ⊗ₖ Y) (min γ ρ) := by
  have ht := lt_min h.pos k.pos
  refine ⟨?_,?_,?_,ht,?_⟩
  · simp [tandem,IsHermitian,conjTranspose_kronecker,h.adj.eq,k.adj.eq]
  · rw [conjTranspose_kronecker,← mul_kronecker_mul,h.orth,k.orth,one_kronecker_one]
  · simp [tandem,Matrix.add_mul,← mul_kronecker_mul,h.low,k.low]
  have h₁ := (h.at_least (min_le_left γ ρ)).kronecker (PosSemidef.one (n:=K))
  have h₂ := (PosSemidef.one (n:=I)).kronecker (k.at_least (min_le_right γ ρ))
  have h₃ := (h.compl_ge.kronecker k.compl_ge).smul ht.le
  convert (h₁.add h₂).add h₃ using 1
  simp only [tandem,conjTranspose_kronecker,← mul_kronecker_mul,kron_sub_left,kron_sub_right,
    smul_kronecker,kronecker_smul,one_kronecker_one,smul_sub]
  abel

theorem Gapped.rename (h : Gapped A W γ) (e : K ≃ I) :
    Gapped (A.submatrix e e) (W.submatrix e (Equiv.refl J)) γ := by
  refine ⟨h.adj.submatrix _,?_,?_,h.pos,?_⟩
  · rw [conjTranspose_submatrix,submatrix_mul_equiv,h.orth,submatrix_one_equiv]
  · rw [submatrix_mul_equiv,h.low]; rfl
  rw [conjTranspose_submatrix,submatrix_mul_equiv]
  have he := h.gap.submatrix e
  have hf : (A - γ • (1 - W * Wᴴ)).submatrix e e =
      A.submatrix e e - γ • ((1 : Mat I).submatrix e e - (W * Wᴴ).submatrix e e) := rfl
  rw [hf,submatrix_one_equiv] at he
  exact he


end Virtual

end Exciton
