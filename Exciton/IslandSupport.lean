module

public import Exciton.IslandFocus

/-! The total high-space penalty needed for a rotation is supported on its endpoints. -/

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
variable {w x : ℝ} {V : ι → Mat (Fock Z)}
variable {K : ℕ}
variable {L p n : ℕ} {y : ℝ}

open Thermal
variable {u v τ : ℝ}
variable {C : ℝ}

open Ribbon
variable {J : Finset ι} {g' : Net Z R}

def footprint (G : Links T ι) (J : Finset ι) := J.biUnion G.ends

omit [Fintype T] [Fintype ι] [DecidableEq ι] in
theorem foot_card (G : Links T ι) (h : J.card ≤ 2*d) :
    (footprint G J).card ≤ 4*d := by
  refine (card_biUnion_le ..).trans ?_
  have he (i) : (G.ends i).card = 2 := by simp [Links.ends,G.proper]
  simp only [he,sum_const,smul_eq_mul]
  omega

omit [Fintype T] [DecidableEq ι] in
theorem included (G : Links T ι) (J : Finset ι) : J ⊆ incident G (footprint G J) := by
  intro i hi
  have hl : G.l i ∈ G.ends i := by simp [Links.ends]
  exact in_incident.mpr ⟨_,mem_biUnion.mpr ⟨i,hi,hl⟩,hl⟩


omit [Fintype T] [Fintype ι] [DecidableEq ι] in
theorem footprint_cost (G : Links T ι) (hj : J.card ≤ 2*d) :
    ∑ i ∈ J, (1-D.pairP G i) ≤ (↑(2*d:ℕ):ℝ) • D.faultsAt (footprint G J) := by
  have he (i) (hi : i ∈ J) : 1-D.pairP G i ≤ D.faultsAt (footprint G J) := by
    refine ((D.base (G.l i)).well.cut.union_le (D.base (G.r i)).well.cut
      (D.proj_commute ..)).trans ?_
    have hs : G.ends i ⊆ footprint G J := fun _ h => mem_biUnion.mpr ⟨i,hi,h⟩
    have hh : D.faultsAt (G.ends i) ≤ D.faultsAt (footprint G J) :=
      sum_le_sum_of_subset_of_nonneg hs (fun a _ _ => (D.base a).well.cut.flip.ge)
    rw [faultsAt,Links.ends,sum_insert (by simpa using G.proper i),sum_singleton] at hh
    exact hh
  refine (sum_le_sum he).trans ?_
  rw [sum_const,← Nat.cast_smul_eq_nsmul ℝ]
  exact smul_le_smul_of_nonneg_right (Nat.cast_le.mpr hj) (D.faultsAt_ge _)

end Layout

end Embed

end Exciton
