module

public import Exciton.PoleTrace
public import Exciton.PoleEstimate

/-! Sector restrictions, positivity and free gaps for the two separated islands. -/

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

variable {A₁ A₂ P₁ : Mat (Fock X)} {B₁ B₂ P₂ : Mat (Fock Y)}
    {δ ρ : ℝ}


def joined (A : Mat (Fock X)) (B : Mat (Fock Y)) := lace A 1 + lace 1 B

omit [DecidableEq X] [DecidableEq Y] in
theorem lace_mul (A D : Mat (Fock X)) (B F : Mat (Fock Y)) :
    lace A B * lace D F = lace (A*D) (B*F) := by
  rw [lace,lace,submatrix_mul_equiv,← mul_kronecker_mul,lace]

omit [Fintype X] [Fintype Y] in
theorem lace_id (X Y : Type) [DecidableEq X] [DecidableEq Y] :
    lace (1:Mat (Fock X)) (1:Mat (Fock Y)) = 1 := by
  rw [lace,one_kronecker_one,submatrix_one_equiv]

omit [Fintype X] [Fintype Y] in
theorem joined_adj (ha : A₁.IsHermitian) (hb : B₁.IsHermitian) :
    (joined A₁ B₁).IsHermitian := by
  simp [IsHermitian,joined,lace,conjTranspose_submatrix,conjTranspose_kronecker,ha.eq,hb.eq]

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem lace_ge (ha : 0 ≤ A₁) (hb : 0 ≤ B₁) : 0 ≤ lace A₁ B₁ :=
  (((Matrix.nonneg_iff_posSemidef.mp ha).kronecker (Matrix.nonneg_iff_posSemidef.mp hb)).submatrix
    (shuffle X Y)).nonneg

section
omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
theorem lace_sub_l (A B : Mat (Fock X)) (D : Mat (Fock Y)) :
    lace (A-B) D = lace A D - lace B D := by rw [lace,kron_sub_left]; rfl
theorem lace_sub_r (A : Mat (Fock X)) (B D : Mat (Fock Y)) :
    lace A (B-D) = lace A B - lace A D := by rw [lace,kron_sub_right]; rfl
theorem lace_real_l (A : Mat (Fock X)) (B : Mat (Fock Y)) (s : ℝ) :
    lace (s • A) B = s • lace A B := by rw [lace,smul_kronecker]; rfl
theorem lace_real_r (A : Mat (Fock X)) (B : Mat (Fock Y)) (s : ℝ) :
    lace A (s • B) = s • lace A B := by rw [lace,kronecker_smul]; rfl
end

theorem joined_le (ha : A₁ ≤ A₂) (hb : B₁ ≤ B₂) : joined A₁ B₁ ≤ joined A₂ B₂ := by
  have ht := add_nonneg (lace_ge (sub_nonneg.mpr ha) (show 0 ≤ (1:Mat (Fock Y)) from zero_le_one))
    (lace_ge (show 0 ≤ (1:Mat (Fock X)) from zero_le_one) (sub_nonneg.mpr hb))
  apply sub_nonneg.mp
  simp only [lace_sub_l,lace_sub_r] at ht
  unfold joined
  convert ht using 1
  abel

theorem joined_gap (h : Well A₁ P₁ γ) (k : Well B₁ P₂ ρ) :
    Well (joined A₁ B₁) (lace P₁ P₂) (min γ ρ) := by
  have hp := lt_min h.pos k.pos
  refine ⟨joined_adj h.adj k.adj,⟨?_,?_⟩,?_,hp,?_⟩
  · simp [IsHermitian,lace,conjTranspose_submatrix,conjTranspose_kronecker,h.cut.adj.eq,k.cut.adj.eq]
  · rw [lace_mul,h.cut.square,k.cut.square]
  · rw [joined,Matrix.add_mul,lace_mul,lace_mul,h.low,k.low]
    simp [lace]
  have ht := joined_le ((smul_le_smul_of_nonneg_right (min_le_left γ ρ) h.cut.flip.ge).trans h.gap)
    ((smul_le_smul_of_nonneg_right (min_le_right γ ρ) k.cut.flip.ge).trans k.gap)
  have he := smul_nonneg hp.le (lace_ge h.cut.flip.ge k.cut.flip.ge)
  apply le_trans _ ht
  apply sub_nonneg.mp
  convert he using 1
  simp only [joined,lace_real_l,lace_real_r,lace_sub_l,lace_sub_r,lace_id,smul_sub]
  abel

end Fermi

end Exciton
