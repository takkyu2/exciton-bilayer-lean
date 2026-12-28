module

public import Exciton.ContactFloor

/-! Uniformity over all interior particle counts and site pairs of a fixed contact. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Virtual

open Magnet Cold Weak
open scoped ComplexOrder ComplexConjugate Kronecker
variable {X Y E R : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [Fintype E] [Fintype R] {g : Net X E} {f : Net Y R}
    {m n : ℕ} {U : ℝ} {L : Finset X} {O' : Finset Y} {C : Matrix X Y ℂ}
variable {V : Major X Y} {δ β b t θ : ℝ} {r : ℕ}

theorem finite_floors {I : Type} [Fintype I] (F : I → ℝ → ℝ → ℝ) (b : ℝ)
    (hp : ∀ i, ∃ ε : ℝ, 0 < ε ∧ ∀ t β : ℝ, |t| ≤ ε → 0 < β → β*t^2 = b → ε ≤ F i t β) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t β : ℝ, |t| ≤ ε → 0 < β → β*t^2 = b → ∀ i, ε ≤ F i t β := by
  cases isEmpty_or_nonempty I with
  | inl h => exact ⟨1,one_pos,fun _ _ _ _ _ i => isEmptyElim i⟩
  | inr h =>
    choose ε he hf using hp
    obtain ⟨i,_,hi⟩ := exists_min_image univ ε univ_nonempty
    exact ⟨ε i,he i,fun t β ht hβ hd j => (hi j (mem_univ j)).trans
      (hf j t β (ht.trans (hi j (mem_univ j))) hβ hd)⟩

theorem all_contacts (h : Connected g U) (hs : Alternating g L) (hx : Lᶜ.card < L.card)
    (k : Connected f U) (ks : Alternating f O') (hy : O'ᶜ.card < O'.card)
    (hc : Aligned L O' C δ) (hn : C ≠ 0) (hb : 0 < b) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t β : ℝ, |t| ≤ ε → 0 < β → β*t^2 = b →
      ∀ r, Lᶜ.card + O'ᶜ.card < r → r < L.card + O'.card → ∀ x : X, ∀ y : Y,
        ε ≤ (G (joinedNet g f C t) r U β 0 (.inl x) (.inr y)).re := by
  let I := ↥(Finset.Ioo (Lᶜ.card + O'ᶜ.card) (L.card + O'.card)) × X × Y
  let F := fun (i : I) (t β : ℝ) =>
    (G (joinedNet g f C t) i.1.val U β 0 (.inl i.2.1) (.inr i.2.2)).re
  have hp (i : I) := contact_floor h hs hx k ks hy hc hn hb
    (mem_Ioo.mp i.1.property).1 (mem_Ioo.mp i.1.property).2 i.2.1 i.2.2
  obtain ⟨ε,he,hf⟩ := finite_floors F b hp
  exact ⟨ε,he,fun t β ht hβ hd r hl hr x y =>
    hf t β ht hβ hd (⟨r,mem_Ioo.mpr ⟨hl,hr⟩⟩,x,y)⟩


end Virtual

end Exciton
