module

public import Exciton.Available

/-! Extensive availability of both changes throughout the interior of the charge interval. -/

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

def chances (m k : ℕ) (u : D.Config) := ∑ a, if u a ∈ D.ready m k a then 1 else (0:ℕ)
def first := ∑ a, (D.piece a).leftᶜ.card
def last := ∑ a, (D.piece a).left.card

def margin (m p : ℕ) := Fintype.card T ≤ p * (m - D.first) ∧
  Fintype.card T ≤ p * (D.last - m)

omit [Fintype Z] [DecidableEq Z] [DecidableEq T] in
theorem down_count (hK : ∀ a, Fintype.card (D.piece a).X ≤ K) (m : ℕ) (u : D.Config) :
    D.filling u ≤ D.first + (K+1)*D.chances (m+1) m u := by
  rw [filling,first,chances,Finset.mul_sum,← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  obtain ⟨hl,hr⟩ := mem_Icc.mp (u a).property
  have hb := (card_le_univ (D.piece a).left).trans (hK a)
  by_cases he : (u a).val = (D.piece a).leftᶜ.card
  · omega
  have hh : u a ∈ D.ready (m+1) m a :=
    mem_filter.mpr ⟨mem_univ _,⟨⟨(u a).val - 1,mem_Icc.mpr (by omega)⟩,by dsimp; omega⟩⟩
  rw [ite_eq_left hh,mul_one]
  omega

omit [Fintype Z] [DecidableEq Z] [DecidableEq T] in
theorem up_count (hK : ∀ a, Fintype.card (D.piece a).X ≤ K) (m : ℕ) (u : D.Config) :
    D.last ≤ D.filling u + (K+1)*D.chances m (m+1) u := by
  rw [filling,last,chances,Finset.mul_sum,← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  obtain ⟨hl,hr⟩ := mem_Icc.mp (u a).property
  have hb := (card_le_univ (D.piece a).left).trans (hK a)
  by_cases he : (u a).val = (D.piece a).left.card
  · omega
  have hh : u a ∈ D.ready m (m+1) a :=
    mem_filter.mpr ⟨mem_univ _,⟨⟨(u a).val + 1,mem_Icc.mpr (by omega)⟩,by dsimp; omega⟩⟩
  rw [ite_eq_left hh,mul_one]
  omega

omit [Fintype T] [DecidableEq T] [Fintype Z] [DecidableEq Z] in
theorem ready_card (hK : Fintype.card (D.piece a).X ≤ K) (m k : ℕ) :
    (D.ready m k a).card ≤ K+1 := by
  refine (card_le_univ _).trans ?_
  unfold Spin
  rw [band_card]
  have hh := (card_le_univ (D.piece a).left).trans hK
  omega

end Layout

end Embed

end Exciton
