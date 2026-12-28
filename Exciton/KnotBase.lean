module

public import Exciton.CensusBound
public import Exciton.Mixed

/-! A zero-free criterion for finite sums of weights multiplicative across separated regions. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Knots

open Expansion Census
variable {I : Type} [DecidableEq I] {J K S T : Finset I} {i : I}
    {G : I → Finset I} {W : Finset I → ℂ} {ε : ℝ} {D : ℕ}

structure Local (G : I → Finset I) (W : Finset I → ℂ) (D : ℕ) (ε : ℝ) : Prop where
  empty : W ∅ = 1
  split : ∀ {J S}, Disjoint J S → Disjoint (nearby G J) S → W (J ∪ S) = W J * W S
  cap : ∀ i, (G i).card ≤ D
  size : ∀ J, ‖W J‖ ≤ ε^J.card
  nonneg : 0 ≤ ε
  small : ε*2^D ≤ 1/4

def sumAt (W : Finset I → ℂ) (S : Finset I) := subtotal W ∅ S

def rim (G : I → Finset I) (J S : Finset I) := S ∩ nearby G J

def bill (G : I → Finset I) (ε : ℝ) (J S : Finset I) :=
  ε^J.card * (2:ℝ)^(rim G J S).card

def bound (G : I → Finset I) (W : Finset I → ℂ) (ε : ℝ) (S : Finset I) :=
  ∀ J : Finset I, Disjoint J S →
    ‖subtotal W J S‖ ≤ bill G ε J S * ‖sumAt W S‖

theorem rim_sub (G : I → Finset I) (i : I) (J S : Finset I) :
    rim G (insert i J) S ⊆ rim G J S ∪ G i := by
  intro p hp
  simp only [rim,nearby,mem_inter,mem_biUnion,mem_insert] at hp
  obtain ⟨a,⟨k,hk,he⟩⟩ := hp
  rcases hk with rfl|hk
  · exact mem_union_right _ he
  exact mem_union_left _ (mem_inter.mpr ⟨a,mem_biUnion.mpr ⟨k,hk,he⟩⟩)

theorem rim_insert (hi : i ∈ nearby G J) :
    rim G J (insert i S) = insert i (rim G J S) := by
  ext p
  simp [rim]
  grind

namespace Local

variable (h : Local G W D ε)
include h

theorem singleton (i : I) (S : Finset I) :
    bill G ε {i} S ≤ ε*2^D := by
  have ha : (rim G {i} S).card ≤ D := by
    apply le_trans (card_le_card inter_subset_right)
    simpa [nearby] using h.cap i
  rw [bill,card_singleton,pow_one]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) ha) h.nonneg

theorem grow (hi : i ∉ J) (S : Finset I) :
    bill G ε (insert i J) S ≤ bill G ε J S * (1/4) := by
  have ha := (card_le_card (rim_sub G i J S)).trans ((card_union_le ..).trans
    (Nat.add_le_add_left (h.cap i) _))
  have he := h.nonneg
  rw [bill,bill,card_insert_of_notMem hi,pow_succ]
  calc
    _ ≤ ε^J.card * ε * 2^((rim G J S).card+D) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) ha) (by positivity)
    _ = ε^J.card * 2^(rim G J S).card * (ε*2^D) := by rw [pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h.small (by positivity)

end Local

end Knots

end Exciton
