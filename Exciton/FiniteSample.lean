module

public import Exciton.FiniteRates

/-! Representing a grouped contact by a matrix of bounded integers and one orientation bit. -/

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
variable {κ Y : Type} [Fintype κ] (K : κ → Island Y U) {n p m : ℕ} {x w u : ℝ}

omit [Fintype ι] [Fintype T] [Fintype Z] [DecidableEq Z] in
theorem edge_card (hr : Routed π G g α) (hd : Cap π g d) (i : ι) :
    (univ.filter fun r => α r = i).card ≤ d := by
  refine le_trans (card_le_card ?_) (hd (G.l i))
  intro r hs
  obtain ⟨_,rfl⟩ := mem_filter.mp hs
  refine mem_filter.mpr ⟨mem_univ r,?_⟩
  rw [endpointSet,← hr r]
  simp [Links.ends]

omit [Fintype T] [Fintype Z] [Fintype ι] in
theorem integral_entries (hr : Routed π G g α) (hd : Cap π g d) (h : ∀ r, g.amp r = 1)
    (i : ι) {X Y : Type} (p : X → Z) (q : Y → Z) :
    ∃ M : X → Y → Fin (d+1),
      entries p q g α i = Matrix.of fun x y => ((M x y).val:ℂ) := by
  let F := univ.filter fun r => α r = i
  let E := fun x y => F.filter (connects (p x) (q y) g)
  have he (x y) : (E x y).card ≤ d :=
    (card_filter_le _ _).trans (edge_card hr hd i)
  refine ⟨fun x y => ⟨(E x y).card,Nat.lt_succ_of_le (he x y)⟩,?_⟩
  ext x y
  simp [entries,E,F,h]

theorem sample_lower (a c : κ) (A : Matrix (K a).X (K c).X ℂ) (u : ℝ)
    (hu : u*u = 1)
    (he : ∃ M : (K a).X → (K c).X → Fin (d+1),
      A = Matrix.of fun x y => ((M x y).val:ℂ))
    (hp : 0 < ((K a).jumpAt (K c) A u).re) :
    jumpRate K d ≤ ((K a).jumpAt (K c) A u).re := by
  obtain ⟨M,rfl⟩ := he
  have hm : u = 1 ∨ u = -1 := by
    have hh : (u-1)*(u+1) = 0 := by linarith
    rcases mul_eq_zero.mp hh with he|he <;> [left;right] <;> linarith
  rcases hm with rfl|rfl
  · exact least_le (v:=sample K d) ⟨a,c,M,true⟩ hp
  exact least_le (v:=sample K d) ⟨a,c,M,false⟩ hp

end Embed

end Exciton
