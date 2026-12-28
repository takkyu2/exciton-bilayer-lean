module

public import Exciton.Effort

/-! Moving a prescribed occupation pattern with two transpositions has a volume-independent cost. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Spread

open Weak Cold
variable {X E : Type} [DecidableEq X] [Fintype X] [Fintype E] {m : ℕ}
    {g : Net X E} {U β r h a p : ℝ} {D : ℕ} {x y u v : X}

def exchange (m : ℕ) (x y u v : X) :=
  vacant m x y * (switch m (Equiv.swap u x v) y * switch m u x)

theorem exchange_effort (hs : Sparse g univ D) (hw : ∀ e, |g.amp e| ≤ a) (ha : 0 ≤ a)
    (hu : 0 < U) (m : ℕ) (x y u v : X) :
    Effort (joint g m U) (exchange m x y u v) 50 (155 * hopCost a U D) := by
  let L := hopCost a U D
  have h₁ := Effort.one (joint g m U)
  have ht := hop_effort hs hw ha hu m
  have sw (i j) : Effort (joint g m U) (switch m i j) 5 (4*L) := by
    exact ((((h₁.sub (ht i i)).sub (ht j j)).add (ht i j)).add (ht j i)).mono
      (by norm_num) (by unfold L; linarith)
  refine (((h₁.sub (ht x x)).mul (ht y y)).mul ((sw _ _).mul (sw _ _))).mono ?_ ?_
  · norm_num
  unfold L; linarith

theorem exchange_forward (m : ℕ) (x y u v : X) :
    exchange m x y u v * (exchange m x y u v)ᴴ = vacant m x y := by
  let i := Equiv.swap u x v
  rw [exchange,conjTranspose_mul,conjTranspose_mul,(switch_adj ..).eq,(switch_adj ..).eq,
    (vacant_adj ..).eq]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (switch m u x) (switch m u x),switch_sq,one_mul,
    ← Matrix.mul_assoc (switch m i y) (switch m i y),switch_sq,one_mul,vacant_sq]

theorem exchange_back (h : x ≠ y) (k : u ≠ v) (m : ℕ) :
    (exchange m x y u v)ᴴ * exchange m x y u v = vacant m u v := by
  let i := Equiv.swap u x v
  have hi : i ≠ x := fun e => k ((Equiv.swap u x).injective
    ((Equiv.swap_apply_left ..).trans e.symm))
  let T := switch m i y * switch m u x
  have ht : Tᴴ * T = 1 := by
    rw [show T = switch m i y * switch m u x from rfl,conjTranspose_mul,(switch_adj ..).eq,(switch_adj ..).eq,
      Matrix.mul_assoc,← Matrix.mul_assoc (switch m i y),switch_sq,one_mul,switch_sq]
  have he : exchange m x y u v = T * vacant m u v := by
    unfold T
    rw [Matrix.mul_assoc,switch_vacant,← Matrix.mul_assoc,switch_vacant,
      Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne hi.symm h,
      show Equiv.swap u x v = i from rfl,Equiv.swap_apply_left]
    rw [Matrix.mul_assoc]
    rfl
  rw [he,conjTranspose_mul,(vacant_adj ..).eq,Matrix.mul_assoc,
    ← Matrix.mul_assoc Tᴴ,ht,one_mul,vacant_sq]

def price (p β a U : ℝ) (D : ℕ) := 7750 * β * hopCost a U D / p

theorem exchange_pay (hg : Proper g) (hm : m ≤ Fintype.card X)
    (hs : Sparse g univ D) (hw : ∀ e, |g.amp e| ≤ a) (ha : 0 ≤ a)
    (hu : 0 < U) (hb : 0 < β) (hp : 0 < p) (h : x ≠ y) (k : u ≠ v)
    (hl : p ≤ mixed (heat g m U β 0 0) (vacant m u v) 1) :
    p / Real.exp (price p β a U D) ≤ mixed (heat g m U β 0 0) (vacant m x y) 1 := by
  let K := joint g m U
  let Y := exchange m x y u v
  let W := here Y
  have hz := Z_pos g hm U β 0 0
  rw [Z,physical hg] at hz
  have hK : (β • K).IsHermitian :=
    (scatter_adj (drift_adj ..) (fun i => O_adj m i i) U).smul (by simp [IsSelfAdjoint])
  have h₁ := exchange_effort hs hw ha hu m x y u v
  have h₂ : Bound (bracket (β • K) W) (β * (155 * hopCost a U D)) := by
    rw [flip_bracket,bracket_real,← smul_neg,← flip_bracket]
    simpa only [abs_of_pos hb] using h₁.2.real β
  have hb₀ : p ≤ mean (exp (β • K)) (Wᴴ * W) := by
    unfold W Y
    rw [← here_adj,← here_mul,exchange_back h k]
    rw [physical hg] at hl
    exact hl
  have hn : 0 ≤ price p β a U D := by unfold price hopCost; positivity
  have hc : 50 * (β * (155 * hopCost a U D)) ≤ price p β a U D * p := by
    rw [price,div_mul_cancel₀ _ hp.ne']
    exact le_of_eq (by ring)
  have he := balance hK hz h₁.1 h₂ hb₀ hn hc
  change _ ≤ mean _ (W * Wᴴ) at he
  unfold W Y at he
  rw [← here_adj,← here_mul,exchange_forward] at he
  rw [physical hg]
  exact he


end Spread

end Exciton
