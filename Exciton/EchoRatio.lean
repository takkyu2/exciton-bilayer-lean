module

public import Exciton.KnotStable

/-! Propagate a boundary comparison through a ratio with a prescribed occupied core. -/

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

open Filter Topology
variable {Y Y' : ℕ → Finset I → ℂ} {z w : ℂ}

variable {W' : Finset I → ℂ} {k : ℕ} {R : ℕ → I → Prop}

def share (W : Finset I → ℂ) (J S : Finset I) := subtotal W J S / sumAt W S

structure Buffer (G : I → Finset I) (R : ℕ → I → Prop) : Prop where
  weaken : ∀ k i, R (k+1) i → R k i
  step : ∀ k i j, R (k+1) i → j ∈ G i → R k j

def alike (W W' : Finset I → ℂ) (R : ℕ → I → Prop) :=
  ∀ J, (∀ i ∈ J, R 1 i) → W J = W' J

namespace Local
variable (h : Local G W D ε)
include h

theorem share_price (hd : Disjoint J S) : ‖share W J S‖ ≤ bill G ε J S := by
  rw [share,norm_div,div_le_iff₀ (norm_pos_iff.mpr (h.never S))]
  exact h.control S J hd

theorem share_single (hi : i ∉ S) : ‖share W {i} S‖ ≤ ε*2^D :=
  (h.share_price (by simp [hi])).trans (h.singleton i S)

theorem extend (hi : i ∉ S) :
    sumAt W (insert i S) = (1+share W {i} S) * sumAt W S := by
  rw [add_mul,one_mul,share,div_mul_cancel₀ _ (h.never S)]
  rw [sumAt,subtotal_insert W hi,insert_empty]
  rfl

theorem share_step (hi : i ∉ S) :
    share W J (insert i S) * (1+share W {i} S) = share W J S + share W (insert i J) S := by
  apply mul_right_cancel₀ (h.never S)
  rw [mul_assoc,← h.extend hi,share,div_mul_cancel₀ _ (h.never _),subtotal_insert W hi,
    add_mul,share,share,div_mul_cancel₀ _ (h.never _),div_mul_cancel₀ _ (h.never _)]

theorem free_share (hd : Disjoint J S) (ha : Disjoint (nearby G J) S) : share W J S = W J := by
  rw [share,div_eq_iff (h.never _)]
  simp only [sumAt,subtotal,empty_union,mul_sum]
  exact sum_congr rfl fun T ht =>
    h.split (hd.mono_right (mem_powerset.mp ht)) (ha.mono_right (mem_powerset.mp ht))

theorem add_price (hi : i ∉ J) (S : Finset I) :
    bill G ε (insert i J) S ≤ bill G ε J S * (ε*2^D) := by
  have ha := (card_le_card (rim_sub G i J S)).trans ((card_union_le ..).trans
    (Nat.add_le_add_left (h.cap i) _))
  have he := h.nonneg
  rw [bill,bill,card_insert_of_notMem hi,pow_succ]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) ha)
    (by positivity : 0 ≤ ε^J.card*ε)).trans_eq ?_
  rw [pow_add]
  ring

end Local

end Knots

end Exciton
