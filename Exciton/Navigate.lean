module

public import Exciton.Selective

/-! Exact-number irreducibility and strict positivity of positive eigenmatrices. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Magnet

open Cold
open scoped ComplexOrder ComplexConjugate Kronecker
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {A B C D K : Mat I} {V : Mat J} {v : J → ℂ} {r : ℝ}
open Spread Weak
variable {X E : Type} [Fintype X] [DecidableEq X] [Fintype E] {m : ℕ}
    {g : Net X E} {U e : ℝ} {M : Mat (Fixed X m)} {x y z : X} {a b : Fixed X m}

theorem exchange_slot (hn : a ≠ b) :
    ∃ (c : Fixed X m) (x y : X), O m x y c a ≠ 0 ∧
      (c.val \ b.val).card < (a.val \ b.val).card := by
  have hh : a.val.card = b.val.card := a.property.trans b.property.symm
  obtain ⟨y,hya,hyb⟩ := not_subset.mp
    (show ¬ a.val ⊆ b.val from fun h => hn (Subtype.ext (eq_of_subset_of_card_le h hh.ge)))
  obtain ⟨x,hxb,hxa⟩ := not_subset.mp
    (show ¬ b.val ⊆ a.val from fun h => hn.symm (Subtype.ext (eq_of_subset_of_card_le h hh.le)))
  have hx : x ∉ a.val.erase y := fun h => hxa (mem_erase.mp h).2
  let c : Fixed X m := ⟨insert x (a.val.erase y),by
    rw [card_insert_of_notMem hx,card_erase_add_one hya,a.property]⟩
  refine ⟨c,x,y,?_,card_lt_card ?_⟩
  · have hf : flipAt x c.val = a.val.erase y := by
      simp [c,flipAt,hx]
    have ht : flipAt y (a.val.erase y) = a.val := by simp [flipAt,hya]
    rw [O,submatrix_apply,singleHop_apply,hf,ht,ite_eq_left
      ⟨mem_insert_self ..,notMem_erase _ _,rfl⟩]
    unfold jw
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num))
  constructor
  · intro z hz
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hz
    rcases mem_insert.mp h₁ with rfl|h₁
    · contradiction
    exact mem_sdiff.mpr ⟨(mem_erase.mp h₁).2,h₂⟩
  · intro h
    have hh' := (mem_sdiff.mp (h (mem_sdiff.mpr ⟨hya,hyb⟩))).1
    rcases mem_insert.mp hh' with rfl|h'
    · contradiction
    exact notMem_erase _ _ h'

theorem traverse (h : ∀ x y, Guards M (O m x y)) (a b : Fixed X m)
    (ha : M *ᵥ Pi.single a 1 = 0) : M *ᵥ Pi.single b 1 = 0 := by
  induction ht : (a.val \ b.val).card using Nat.strong_induction_on generalizing a with
  | ind n ih =>
    by_cases he : a = b
    · subst b; exact ha
    obtain ⟨c,x,y,hc,hl⟩ := exchange_slot he
    rw [ht] at hl
    apply ih _ hl c _ rfl
    apply select_vector (fun i => h i i) (h x y _ ha)
    rw [mulVec_single_one]
    exact hc

theorem irreducible (h : ∀ x y, Guards M (O m x y)) (hm : M ≠ 0) :
    Function.Injective M.mulVec := by
  intro u v he
  by_contra hh
  obtain ⟨a,ha⟩ := Function.ne_iff.mp (sub_ne_zero.mpr hh)
  have ht := select_vector (M := M) (fun x => h x x) (v := u-v)
    (by rw [mulVec_sub,he,sub_self]) a ha
  apply hm
  ext i j
  have hz := traverse h a j ht
  rw [mulVec_single_one] at hz
  exact congrFun hz i

theorem Ground.strict (h : Ground (H g m U 0 0) e M) (hc : M.PosSemidef)
    (hg : Proper g) (hw : ∀ i, 0 < g.amp i) (hl : Linked g) (hu : 0 < U)
    (hn : M ≠ 0) : M.PosDef :=
  posDef_iff_posSemidef_and_mulVec_injective.mpr
    ⟨hc,irreducible (h.bilinears hc hg hw hl hu) hn⟩

end Magnet

end Exciton
