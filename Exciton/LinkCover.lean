module

public import Exciton.LinkExpand

/-! Recover the physical bundle exactly, including reversed phases. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Embed

open Cold Weak Virtual Magnet Circuit
open scoped ComplexOrder ComplexConjugate Kronecker
variable {X Y Z E R : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [Fintype E] [Fintype R]
    {p : X → Z} {q : Y → Z} {x x' : X} {y y' : Y} {z z' : Z}
    {g : Net X E} {f : Net Y R} {m n : ℕ} {U γ : ℝ}
    {L : Finset X} {O' : Finset Y} {C : Matrix X Y ℂ}
variable {e : X ⊕ Y ≃ Z} {M : Change X Y Z}

variable {δ θ : ℝ} {N : Major X Y} {s : X ⊕ Y → Z}
variable {F ι : Type} [Fintype F] [DecidableEq ι]
    {u : Net Z F} {i : ι} {α : F → ι} {ψ : F → ℝ}

def Covered (p : X → Z) (q : Y → Z) (u : Net Z F) (α : F → ι) (i : ι) :=
  ∀ r, α r = i → ∃ x y, connects (p x) (q y) u r

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype F]
  [Fintype Z] [DecidableEq Z] in
theorem unique_match (hp : Function.Injective (Sum.elim p q)) {r : F}
    (h : connects (p x) (q y) u r) (k : connects (p x') (q y') u r) : x = x' ∧ y = y' := by
  have hl (a b : X) : p a = p b → a = b :=
    fun he => Sum.inl.inj (@hp (Sum.inl a) (Sum.inl b) he)
  have hr (a b : Y) : q a = q b → a = b :=
    fun he => Sum.inr.inj (@hp (Sum.inr a) (Sum.inr b) he)
  have hn (a : X) (b : Y) : p a ≠ q b :=
    fun he => Sum.inl_ne_inr (@hp (Sum.inl a) (Sum.inr b) he)
  rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> rcases k with ⟨k₁,k₂⟩ | ⟨k₁,k₂⟩
  · exact ⟨hl _ _ (h₁.symm.trans k₁),hr _ _ (h₂.symm.trans k₂)⟩
  · exact (hn _ _ (h₁.symm.trans k₁)).elim
  · exact (hn _ _ (h₂.symm.trans k₂)).elim
  exact ⟨hl _ _ (h₂.symm.trans k₂),hr _ _ (h₁.symm.trans k₁)⟩

omit [DecidableEq X] [DecidableEq Y] in
theorem Covered.to_matrix (h : Covered p q u α i) (hp : Function.Injective (Sum.elim p q))
    (hs : UniformPhase p q u α i ψ θ) :
    matrixLink p q (entries p q u α i) θ = bundle α u ψ i := by
  rw [matrix_terms,bundle]
  refine sum_congr rfl fun r hr => ?_
  obtain ⟨x,y,he⟩ := h r (mem_filter.mp hr).2
  rw [sum_eq_single x]
  · rw [sum_eq_single y,ite_eq_left he]
    · exact hs.value (mem_filter.mp hr).2 he
    · exact fun a _ ha => ite_eq_right fun hm => ha (unique_match hp hm he).2
    simp
  · intro a _ ha
    exact sum_eq_zero fun b _ => ite_eq_right fun hm => ha (unique_match hp hm he).1
  simp


end Embed

end Exciton
