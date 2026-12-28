module

public import Exciton.SeaFree
public import Exciton.SeaCharge

/-! An entangled sea saturates the compressed interaction minimum. -/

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


theorem cut_trial [Nonempty I] (h : A.IsHermitian) (hp : Cut P)
    {v : I → ℂ} (hv : v ≠ 0) (hu : P *ᵥ v = v) (he : (P*A*P) *ᵥ v = a • v) :
    bottom h ≤ a := by
  have ht := (((lowest_psd h).conjTranspose_mul_mul_same P).dotProduct_mulVec_nonneg v).1
  rw [hp.adj.eq,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_one,hp.square,sub_mulVec,he,smul_mulVec,hu,dotProduct_sub,dotProduct_smul,
    dotProduct_smul,Complex.sub_re,Complex.smul_re,Complex.smul_re,smul_eq_mul,
    smul_eq_mul,Complex.zero_re,sub_nonneg] at ht
  exact le_of_mul_le_mul_right ht (weight_pos hv)

theorem form_flat (g : Net X E) : form g *ᵥ flat (occupied g) = 0 := by
  have he (x : X) : (localOcc g x).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (localOcc_ge g x)).isHermitian
  rw [form,Matrix.sum_mulVec]
  refine sum_eq_zero fun x _ => ?_
  rw [← mulVec_mulVec,deviation,diff_flat (he x) (localOcc_comm g x).symm,mulVec_zero]

theorem trial_sea (g : Net X E) : both g *ᵥ flat (occupied g) = flat (occupied g) := by
  change cross _ _ *ᵥ _ = _
  rw [flat_cross,(occupied_cut g).adj.eq,(occupied_cut g).square,(occupied_cut g).square]

theorem upper (hg : Proper g) (hs : Alternating g L) (U : ℝ) :
    bottom (atHalf_hermitian g U) ≤ baseline g + U * price g := by
  have hv : flat (occupied g) ≠ 0 :=
    fun he => sea_ne (kinetic_adj g) (flat_inj (he.trans flat_zero.symm))
  obtain ⟨r,h⟩ := free_well g
  apply cut_trial (atHalf_hermitian g U) (both_cut g) hv (trial_sea g)
  rw [kinetic_exact hg,Matrix.mul_add,Matrix.mul_add,Matrix.add_mul,Matrix.add_mul,
    Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,Matrix.smul_mul,
    (both_cut g).square,h.start,Matrix.zero_mul,zero_add,compressed_onsite hs,
    add_mulVec,smul_mulVec,smul_mulVec,← mulVec_mulVec,trial_sea,add_mulVec,
    smul_mulVec,smul_mulVec,form_flat,smul_zero,add_zero,one_mulVec,smul_smul,add_smul]

end Fermi

end Exciton
