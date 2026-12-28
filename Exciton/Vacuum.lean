module

public import Exciton.CAR

/-! Build a Fock basis from any finite family of canonical anticommuting modes. -/

@[expose] public section
noncomputable section
open Finset Matrix
open scoped ComplexConjugate Kronecker
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Orbital

variable {M J : Type} [Fintype M] [DecidableEq M] [Fintype J] [DecidableEq J]
    {c : M → Bool → Mat J} {x y : M} {s : Finset M}

structure Canonical (c : M → Bool → Mat J) : Prop where
  adj : ∀ x p, (c x p)ᴴ = c x (!p)
  anti : ∀ x y p q, c x p * c y q + c y q * c x p = if x = y ∧ p ≠ q then 1 else 0

omit [Fintype M] in
theorem Canonical.square (h : Canonical c) (x : M) (p : Bool) : c x p * c x p = 0 := by
  have hh := h.anti x x p p
  simp only [ne_eq,not_true_eq_false,and_false,ite_false] at hh
  ext i j
  have he := congrArg (fun A : Mat J => A i j) hh
  change (c x p * c x p) i j + (c x p * c x p) i j = 0 at he
  exact (add_self_eq_zero.mp he)

omit [Fintype M] in
theorem Canonical.move (h : Canonical c) (he : x ≠ y) (p q : Bool) (v : J → ℂ) :
    c x p *ᵥ c y q *ᵥ v = -(c y q *ᵥ c x p *ᵥ v) := by
  have hh := h.anti x y p q
  rw [ite_eq_right (fun h => he h.1),add_eq_zero_iff_eq_neg] at hh
  rw [mulVec_mulVec,mulVec_mulVec,hh,neg_mulVec]

omit [Fintype M] in
theorem Canonical.vacuum [Nonempty J] (h : Canonical c) (s : Finset M) :
    ∃ v : J → ℂ, v ≠ 0 ∧ ∀ x ∈ s, c x false *ᵥ v = 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,one_ne_zero,by simp⟩
  | @insert x s hx ih =>
    obtain ⟨v,hv,hc⟩ := ih
    by_cases he : c x false *ᵥ v = 0
    · refine ⟨v,hv,?_⟩
      intro y hy
      rcases mem_insert.mp hy with rfl | hy
      · exact he
      exact hc y hy
    refine ⟨_,he,?_⟩
    intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · rw [mulVec_mulVec,h.square,zero_mulVec]
    rw [h.move (show y ≠ x by rintro rfl; contradiction),hc y hy,mulVec_zero,neg_zero]

/-- Ordered occupations can be built in any order once the Jordan-Wigner sign
of the newly inserted mode is included. -/
def addMode (c : M → Bool → Mat J) (x : M) (s : Finset M) (v : J → ℂ) :=
  jw x s • (c x true *ᵥ v)

theorem Canonical.swap (h : Canonical c) (hx : x ∉ s) (hy : y ∉ s) (he : x ≠ y)
    (v : J → ℂ) : addMode c x (insert y s) (addMode c y s v) =
      addMode c y (insert x s) (addMode c x s v) := by
  simp only [addMode,mulVec_smul,smul_smul,h.move he true true v,jw_insert hx,jw_insert hy]
  rcases lt_or_gt_of_ne ((Fintype.equivFin M).injective.ne he) with hl | hl <;>
    simp [hl,hl.not_gt,mul_comm]

inductive Formed (c : M → Bool → Mat J) (v : J → ℂ) : Finset M → (J → ℂ) → Prop
| empty : Formed c v ∅ v
| more {s : Finset M} {w : J → ℂ} (x : M) (hx : x ∉ s) (hw : Formed c v s w) :
    Formed c v (insert x s) (addMode c x s w)

omit [DecidableEq J] in
theorem formed_exists (c : M → Bool → Mat J) (v : J → ℂ) (s : Finset M) :
    ∃ w, Formed c v s w := by
  induction s using Finset.induction_on with
  | empty => exact ⟨_,.empty⟩
  | @insert x s hx ih =>
    obtain ⟨w,hw⟩ := ih
    exact ⟨_,.more x hx hw⟩

theorem Formed.extract {v w : J → ℂ} (hw : Formed c v s w) (h : Canonical c) (hx : x ∈ s) :
    ∃ z, Formed c v (s.erase x) z ∧ w = addMode c x (s.erase x) z := by
  induction hw with
  | empty => simp at hx
  | @more t w y hy hw ih =>
    by_cases he : x = y
    · subst x
      rw [erase_insert hy]
      exact ⟨w,hw,rfl⟩
    have hxt := (mem_insert.mp hx).resolve_left he
    obtain ⟨z,hz,rfl⟩ := ih hxt
    rw [erase_insert_of_ne (Ne.symm he)]
    have hy' : y ∉ t.erase x := fun h => hy (mem_erase.mp h).2
    refine ⟨_,.more y hy' hz,?_⟩
    have hh := h.swap hy' (notMem_erase _ _) (Ne.symm he) z
    rwa [insert_erase hxt] at hh

omit [DecidableEq J] in
theorem Formed.nil {v w : J → ℂ} (hw : Formed c v s w) (he : s = ∅) : w = v := by
  cases hw with
  | empty => rfl
  | more _ _ _ => simp at he

theorem Formed.unique {v w z : J → ℂ} (hw : Formed c v s w) (h : Canonical c)
    (hz : Formed c v s z) : w = z := by
  induction hw generalizing z with
  | empty => exact (hz.nil rfl).symm
  | @more s w x hx hw ih =>
    obtain ⟨u,hu,rfl⟩ := hz.extract h (mem_insert_self ..)
    rw [erase_insert hx] at hu ⊢
    rw [ih hu]

end Orbital
end Exciton
