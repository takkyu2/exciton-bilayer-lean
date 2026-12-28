module

public import Exciton.PortTerms

/-! Eliminate the inactive components of a network and reindex the active terms, uniformly over twists. -/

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

variable {J : Type} [Fintype J] {f : J → ι} {l q : J → T}

def closedPart (G : Links T ι) (g : Net Z R) (α : R → ι) (f : J → ι) :=
  ∑ i ∈ (univ.image f)ᶜ, D.closedCost g α i (G.l i) (G.r i)

omit [Fintype Z] in
theorem network_sum (hs : D.Phases G g α θ δ ϕ)
    (hf : Function.Injective f)
    (hl : ∀ j, G.l (f j) = l j) (hq : ∀ j, G.r (f j) = q j)
    (ho : ∀ i, D.largeAt (G.l i) → D.largeAt (G.r i) → ∃ j, f j = i)
    (ha : ∀ j, D.colorAt g α (f j) (l j) (q j) 1)
    (hb : ∀ j, entries (D.piece (l j)).p (D.piece (q j)).p g α (f j) ≠ 0) :
    D.network G g α δ ϕ = D.closedPart G g α f • 1 +
      ∑ j, D.effect g α (f j) (l j) (q j) 1 (ϕ (f j)) := by
  rw [network_as,← sum_add_sum_compl (univ.image f),add_comm,closedPart,
    Finset.sum_smul,Finset.sum_image hf.injOn]
  congr 1
  · apply sum_congr rfl
    intro i hi
    apply D.effect_closed
    rintro ⟨ha,hb⟩
    obtain ⟨j,hj⟩ := ho i ha hb
    exact mem_compl.mp hi (mem_image.mpr ⟨j,mem_univ _,hj⟩)
  apply sum_congr rfl
  intro j _
  rw [hl j,hq j,D.color_fixed hs (hl j) (hq j) (ha j) (hb j)]

end Layout

end Embed

end Exciton
