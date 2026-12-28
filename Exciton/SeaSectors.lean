module

public import Exciton.SeaFree
public import Exciton.ChargeCut

/-! Sector resolution of the charge and its absolute value on the physical bilayer Fock space. -/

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


def countsSet (X : Type) [Fintype X] := range (Fintype.card X + 1)

theorem counts_sum (X : Type) [Fintype X] [DecidableEq X] :
    ∑ m ∈ countsSet X, ∑ k ∈ countsSet X, sectionAt X m k = 1 := by
  ext i j
  have h₁ : i.1.card ∈ countsSet X := mem_range.mpr (Nat.lt_succ_of_le (card_le_univ _))
  have h₂ : i.2.card ∈ countsSet X := mem_range.mpr (Nat.lt_succ_of_le (card_le_univ _))
  by_cases he : i = j
  · simp [Matrix.sum_apply,sectionAt,← he,counts,ite_and,Matrix.one_apply,h₁,h₂]
  simp [Matrix.sum_apply,sectionAt,he]

theorem hole_total (X : Type) [Fintype X] [DecidableEq X] (m k : ℕ) :
    species (Magnet.mass X) true * sectionAt X m k = (k:ℝ) • sectionAt X m k := by
  rw [species_diag]
  ext i j
  rw [diagonal_mul,Matrix.smul_apply,Complex.real_smul]
  by_cases h : counts i = (m,k)
  · have he : i.2.card = k := congrArg Prod.snd h
    simp [kind,he]
  simp [sectionAt,diagonal_apply,h]

theorem bias_total (X : Type) [Fintype X] [DecidableEq X] (m k : ℕ) :
    bias X * sectionAt X m k = ((m:ℝ)-k) • sectionAt X m k := by
  have hh : bias X = species (Magnet.mass X) false - species (Magnet.mass X) true := by
    change bias X = Magnet.mass X ⊗ₖ bar 1 - 1 ⊗ₖ bar (Magnet.mass X)
    simp [bias,Magnet.mass,bar_hop]
  rw [hh,Matrix.sub_mul,electron_total,hole_total,sub_smul]

def imbalance (X : Type) [Fintype X] [DecidableEq X] :=
  ∑ m ∈ countsSet X, ∑ k ∈ countsSet X, |(m:ℝ)-k| • sectionAt X m k

theorem imbalance_ge (X : Type) [Fintype X] [DecidableEq X] : 0 ≤ imbalance X :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => smul_nonneg (abs_nonneg _) (section_cut _ _ _).ge

theorem section_comm (hh : Conserves counts H) (m k : ℕ) :
    Commute H (sectionAt X m k) := by
  show _ * _ = _ * _
  ext i j
  rw [sectionAt,mul_diagonal,diagonal_mul,mul_comm]
  by_cases hz : H i j = 0
  · simp [hz]
  rw [hh i j hz]

theorem sum_compress (hh : Conserves counts H) :
    ∑ m ∈ countsSet X, ∑ k ∈ countsSet X,
      sectionAt X m k * H * sectionAt X m k = H := by
  have he (m k : ℕ) : sectionAt X m k * H * sectionAt X m k = H * sectionAt X m k := by
    rw [← (section_comm hh m k).eq,Matrix.mul_assoc,(section_cut _ _ _).square]
  simp only [he,← Finset.mul_sum,counts_sum,Matrix.mul_one]

omit [DecidableEq I] in
theorem cut_mono (h : Cut P) (he : A ≤ B) : P*A*P ≤ P*B*P := by
  have ht := (Matrix.le_iff.mp he).conjTranspose_mul_mul_same P
  rw [h.adj.eq,Matrix.mul_sub,Matrix.sub_mul] at ht
  exact Matrix.le_iff.mpr ht

end Fermi

end Exciton
