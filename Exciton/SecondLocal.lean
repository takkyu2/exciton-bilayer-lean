module

public import Exciton.InsideCount
public import Exciton.ExternalField

/-! The reduced interactions are negative and commute with any common bare symmetry. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Embed

open Cold Weak Virtual Magnet Circuit
open scoped ComplexOrder ComplexConjugate MatrixOrder
variable {T ι Z R : Type} [Fintype T] [Fintype ι] [Fintype Z] [Fintype R]
    [DecidableEq T] [DecidableEq ι] [DecidableEq Z] {d : ℕ} {U γ b t β : ℝ}
variable {π : Z → T} {G : Links T ι} {g : Net Z R} {a : T} {i j : ι}
    {α : R → ι} {r : R} {θ : R → ℝ} {S : Mat (Finset Z)} {W : Mat (Fock Z)}

namespace Layout
variable (D : Layout T Z U)
variable {c : T}
variable {s : Finset T}
variable {M N : Mat (Fock Z)} {H H' : Mat D.Config}
variable {δ ϕ : ι → ℝ}
open Defect
variable {m k : ℕ} {ν η : ℝ}
variable {V : ι → Mat (Fock Z)}

omit [Fintype ι] [DecidableEq ι] in
theorem second_comm (G : Links T ι) (V : ι → Mat (Fock Z)) (i : ι)
    (ha : Commute M (D.pairH G i)) (hv : Commute M (V i)) :
    Commute M (D.second G V i) := by
  have hp := ((D.joint G D.automatic i).projection_commutes ha.symm).symm
  have hg : Commute M (green (D.pair_adj G i)) := (diagFun_commutes _ _ ha.symm).symm
  exact ((((hp.mul_right hv).mul_right hg).mul_right hv).mul_right hp).neg_right

omit [Fintype ι] [DecidableEq ι] in
theorem second_nonpos (G : Links T ι) (hv : ∀ i, (V i).IsHermitian) (i : ι) :
    D.second G V i ≤ 0 := by
  have hu := D.joint G D.automatic i
  have hs : 0 ≤ green (D.pair_adj G i) := by
    have he := (Matrix.nonneg_iff_posSemidef.mp hu.ge).conjTranspose_mul_mul_same
      (green (D.pair_adj G i))
    rwa [(green_hermitian _).eq,green_full,← Matrix.nonneg_iff_posSemidef] at he
  have he := (Matrix.nonneg_iff_posSemidef.mp hs).conjTranspose_mul_mul_same
    (V i * D.pairP G i)
  rw [conjTranspose_mul,hu.cut.adj.eq,(hv i).eq,← Matrix.mul_assoc _ (V i),
    ← Matrix.nonneg_iff_posSemidef] at he
  rw [second,neg_nonpos]
  exact he

omit [Fintype T] [Fintype ι] [DecidableEq ι] in
theorem second_incident (ha : a ∈ G.ends i) (V : ι → Mat (Fock Z)) :
    D.P a * D.second G V i = D.second G V i := by
  have hh : D.P a * D.pairP G i = D.pairP G i := by
    rw [Links.ends,mem_insert,mem_singleton] at ha
    rw [pairP,← Matrix.mul_assoc]
    rcases ha with rfl|rfl
    · rw [(D.base _).well.cut.square]
    rw [(D.proj_commute _ _).eq,Matrix.mul_assoc,(D.base _).well.cut.square]
  simp only [second,Matrix.mul_neg,← Matrix.mul_assoc,hh]

end Layout


end Embed

end Exciton
