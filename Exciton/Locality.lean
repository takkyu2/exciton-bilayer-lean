module

public import Exciton.Links

/-! Fermionic locality of the rotated even terms, including the single-site density product. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton.Cold
set_option backward.isDefEq.respectTransparency false

open Orbital Weak

variable {X E : Type} [Fintype X] [DecidableEq X] {d : Pairing X}
    {g : Net X E} {Ω : Finset E} {x y : X} {u : Mode X} {p : Bool}

def Away (d : Pairing X) (u : Mode X) (x : X) := x ≠ u.1 ∧ x ≠ d.mate u.1

theorem away_anti (h : Away d u x) (p b a : Bool) :
    anti (field d x b a) (bit u p) = 0 := by
  have hn : d.mate x ≠ u.1 := fun he => h.2 (by rw [← he,d.inv x])
  have hh (y : X) (hy : y ≠ u.1) : anti (raw d y b a) (bit u p) = 0 :=
    bit_cross (show (y,b) ≠ u by intro he; exact hy (congrArg Prod.fst he)) _ _
  unfold field
  split_ifs <;> simp [anti_add,anti_sub,anti_smul,hh x h.1,hh _ hn]

theorem away_step (hx : Away d u x) (hy : Away d u y) (p b : Bool) :
    bracket (bit u p) (step d x y b) = 0 := by
  have h₁ := eq_neg_of_add_eq_zero_left (away_anti hx p b true)
  have h₂ := eq_neg_of_add_eq_zero_left (away_anti hy p b false)
  change bit u p * (field d x b true * field d y b false) -
    field d x b true * field d y b false * bit u p = 0
  rw [Matrix.mul_assoc (field d x b true),h₂,Matrix.mul_neg,← Matrix.mul_assoc (field d x b true),h₁,
    Matrix.neg_mul,neg_neg,Matrix.mul_assoc,sub_self]

theorem away_interaction (hx : Away d u x) (p : Bool) :
    bracket (bit u p) (interaction d x) = 0 := by
  simp [interaction,bracket_mul,away_step hx hx]

theorem away_edge {e : E} (hx : Away d u (g.dst e)) (hy : Away d u (g.src e))
    (p : Bool) (A B : E → ℝ) (w : ℂ) :
    bracket (bit u p) (edge d g A B w e) = 0 := by
  simp [edge,pairLine,away_step hx hy,away_step hy hx]

def atEnds (g : Net X E) (Ω : Finset E) (x : X) :=
  Ω.filter (fun e => g.src e = x ∨ g.dst e = x)

def Sparse (g : Net X E) (Ω : Finset E) (Δ : ℕ) :=
  ∀ x, (atEnds g Ω x).card ≤ Δ

theorem atEnds_grid {ι : Type} [Fintype ι] [DecidableEq ι] {S : ι → ℕ}
    [∀ i, NeZero (S i)] (w : Torus.Edge S → ℝ) (Ω : Finset (Torus.Edge S)) :
    Sparse (Torus.grid w) Ω (2 * Fintype.card ι) := by
  intro x
  let T (f : Torus.Edge S → Torus.Point S) := Ω.filter (fun i => f i = x)
  have hc (f : Torus.Edge S → Torus.Point S)
      (hf : ∀ i, Function.Injective fun y => f (y,i)) : (T f).card ≤ Fintype.card ι := by
    rw [← card_univ]
    apply card_le_card_of_injOn Prod.snd (fun _ _ => mem_univ _)
    rintro ⟨y,i⟩ hy ⟨z,j⟩ hz hij
    change i = j at hij
    subst j
    exact Prod.ext (hf i ((mem_filter.mp hy).2.trans (mem_filter.mp hz).2.symm)) rfl
  have hs : atEnds (Torus.grid w) Ω x ⊆ T Prod.fst ∪ T Torus.tip := by
    intro e he
    obtain ⟨hi,h|h⟩ := mem_filter.mp he
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,h⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hi,h⟩)
  rw [two_mul]
  exact (card_le_card hs).trans ((card_union_le ..).trans (Nat.add_le_add
    (hc Prod.fst (fun _ => Function.injective_id)) (hc Torus.tip Torus.tip_inj)))

end Exciton.Cold
