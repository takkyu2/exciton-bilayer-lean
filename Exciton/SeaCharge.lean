module

public import Exciton.SeaFormula
public import Exciton.SeaScale

/-! The compressed on-site form controls both signs of the physical excess charge. -/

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


def MinWeight (g : Net X E) (a : ℝ) : Prop :=
  ∀ x, weightAt g x = 0 ∨ a ≤ weightAt g x

theorem minWeight_exists (g : Net X E) : ∃ a, 0 < a ∧ MinWeight g a := by
  let S := univ.filter (fun x => 0 < weightAt g x)
  by_cases hn : S.Nonempty
  · obtain ⟨x,hx,he⟩ := exists_min_image S (weightAt g) hn
    refine ⟨weightAt g x,(mem_filter.mp hx).2,fun y => ?_⟩
    rcases (weight_ge g y).eq_or_lt with hh|hh
    · exact .inl hh.symm
    exact .inr (he _ (mem_filter.mpr ⟨mem_univ _,hh⟩))
  exact ⟨1,one_pos,fun x => Or.inl (le_antisymm (not_lt.mp
    (fun h => hn ⟨x,mem_filter.mpr ⟨mem_univ _,h⟩⟩)) (weight_ge g x))⟩

theorem bias_eq (X : Type) [Fintype X] [DecidableEq X] :
    bias X = ∑ x : X, diff (singleHop x x) := by
  have he (x : X) : diff (singleHop x x) =
      singleHop x x ⊗ₖ 1 - 1 ⊗ₖ singleHop x x := by
    change singleHop x x ⊗ₖ bar 1 - 1 ⊗ₖ bar (singleHop x x) = _
    rw [bar_one,bar_hop]
  simp only [bias,Magnet.mass,kron_sum_left,kron_sum_right,he,sum_sub_distrib]

theorem compressed_bias (hs : Alternating g L) :
    both g * bias X * both g = (∑ x, deviation g x) * both g := by
  rw [bias_eq,Finset.mul_sum,Finset.sum_mul,Finset.sum_mul]
  refine sum_congr rfl fun x _ => ?_
  have he : deviation g x = diff (profile g x) := (diff_shift _ _).symm
  simp only [he,diff,both,Matrix.mul_sub,Matrix.sub_mul,channel_mul,Matrix.mul_one,Matrix.one_mul,
    (occupied_cut g).square,compressed_site hs]

def relative (g : Net X E) (b : ℝ) :=
  onsite X - price g • (1:Mat (Fock X)) - b • bias X

theorem charge_form (hs : Alternating g L) (hm : MinWeight g a) (hb : |2*b| ≤ a) :
    0 ≤ both g * relative g b * both g := by
  let P := both g
  have ht : (2*b) • (∑ x, deviation g x) ≤ form g := by
    rw [form,Finset.smul_sum]
    refine sum_le_sum fun x _ => ?_
    exact diff_slope (localOcc_ge g x) (localOcc_le g x) (localOcc_square g x)
      ((hm x).imp_right (hb.trans ·))
  let A := (1/2:ℝ) • form g - b • (∑ x, deviation g x)
  have ha : 0 ≤ A := by
    have he := smul_le_smul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 1/2)
    rw [smul_smul,show (1/2:ℝ)*(2*b) = b by ring] at he
    exact sub_nonneg.mpr he
  have hr : P * relative g b * P = A * P := by
    unfold relative A P
    rw [Matrix.mul_sub,Matrix.mul_sub,Matrix.sub_mul,Matrix.sub_mul,
      Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,Matrix.smul_mul,
      compressed_onsite hs,compressed_bias hs,(both_cut _).square,Matrix.add_mul,
      Matrix.smul_mul,Matrix.one_mul,Matrix.sub_mul,Matrix.smul_mul,Matrix.smul_mul]
    abel
  have he := ((Matrix.nonneg_iff_posSemidef.mp ha).conjTranspose_mul_mul_same P).nonneg
  have hp : Cut P := both_cut _
  rw [hp.adj.eq,Matrix.mul_assoc,← hr,← Matrix.mul_assoc,← Matrix.mul_assoc,hp.square] at he
  exact he

end Fermi

end Exciton
