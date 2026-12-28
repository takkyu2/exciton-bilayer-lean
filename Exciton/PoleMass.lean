module

public import Exciton.PoleCount

/-! The endpoint weights completely fill or completely empty the zero levels when the rectangular hopping has full rank. -/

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


/-- No accidental zero modes in addition to the sublattice imbalance. -/
def Minimal (g : Net X E) (L : Finset X) : Prop :=
  ∑ x, weightAt g x = (L.card:ℝ) - Lᶜ.card

theorem base_count (hr : Minimal g L) : ∑ x, pedestal g x = (Lᶜ.card:ℝ) := by
  unfold Minimal at hr
  simp only [pedestal,← sum_div,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,hr]
  have he : (L.card:ℝ) + Lᶜ.card = Fintype.card X := by exact_mod_cast card_add_card_compl L
  linarith

theorem pack_count (hs : Alternating g L) (hr : Minimal g L) (m : ℕ) :
    (∑ x, localOcc g x) * packed g m = ((m:ℝ)-Lᶜ.card) • packed g m := by
  have hh : occupied g * Magnet.mass X * occupied g =
      (Lᶜ.card:ℝ) • occupied g + (∑ x, localOcc g x) * occupied g := by
    rw [Magnet.mass,Finset.mul_sum,Finset.sum_mul]
    simp only [compressed_site hs,profile,Matrix.add_mul,Matrix.smul_mul,
      Matrix.one_mul,sum_add_distrib,← Finset.sum_smul,base_count hr,← Finset.sum_mul]
  have ht := congrArg (· * packed g m) hh
  simp only [Matrix.add_mul,Matrix.smul_mul,Matrix.mul_assoc,occupied_pack,mass_pack,
    Matrix.mul_smul] at ht
  rw [sub_smul,ht]
  abel

omit [DecidableEq X] [DecidableEq I] in
theorem no_fields (F : X → Mat I) (h : ∑ x, (F x)ᴴ * F x = 0) (x : X) : F x = 0 :=
  Matrix.conjTranspose_mul_self_eq_zero.mp ((sum_eq_zero_iff_of_nonneg (fun i _ =>
    (posSemidef_conjTranspose_mul_self (F i)).nonneg)).mp h x (mem_univ _))

omit [DecidableEq I] in
theorem factor_field (M P : Mat I) : (M*P)ᴴ*(M*P) = Pᴴ * ((Mᴴ*M)*P) := by
  rw [conjTranspose_mul,Matrix.mul_assoc,Matrix.mul_assoc]

theorem empty_mode (hs : Alternating g L) (hr : Minimal g L) (x : X) :
    (lowMode g x)ᴴ * packed g Lᶜ.card = 0 := by
  apply no_fields (fun i => (lowMode g i)ᴴ * packed g Lᶜ.card) _ x
  have ht := pack_count hs hr Lᶜ.card
  rw [sub_self,zero_smul] at ht
  simp only [factor_field,conjTranspose_conjTranspose,← Finset.mul_sum,← Finset.sum_mul]
  unfold localOcc at ht
  rw [ht,Matrix.mul_zero]

theorem full_mode (hs : Alternating g L) (hr : Minimal g L) (x : X) :
    lowMode g x * packed g L.card = 0 := by
  apply no_fields (fun i => lowMode g i * packed g L.card) _ x
  have ht := pack_count hs hr L.card
  have he (i : X) : (lowMode g i)ᴴ * lowMode g i =
      weightAt g i • (1:Mat (Finset X)) - localOcc g i := eq_sub_of_add_eq (lowMode_eq _ _)
  unfold Minimal at hr
  simp only [factor_field,he,
    ← Finset.mul_sum,← Finset.sum_mul,sum_sub_distrib,← Finset.sum_smul,Matrix.sub_mul,ht,
    Matrix.smul_mul,Matrix.one_mul,hr,sub_self,Matrix.mul_zero]

end Fermi

end Exciton
