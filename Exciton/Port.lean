module

public import Exciton.Rung

/-! Compression of each local raising operator is a positive site coefficient times the total raising matrix. -/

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
variable {s t : Finset X} {c : Fixed X (m+1)} {σ : X → ℂ}

variable {L : Finset X}
variable {F T : Mat (Finset X)} {v' : Fock X → ℂ}

variable {N : Mat (Fixed X (m+1))} {P' : Mat (Fixed X (m+2))}

theorem inc_twice (m : ℕ) (x y : X) (s : Fixed X (m+2)) (t : Fixed X m) :
    (inc (m+1) x * inc m y) s t = (bit x true * bit y true) s.val t.val := by
  rw [Matrix.mul_apply,Matrix.mul_apply]
  refine sum_bij_ne_zero (fun i _ _ => i.val) (fun _ _ _ => mem_univ _)
    (fun _ _ _ _ _ _ h => Subtype.ext h) ?_ (fun _ _ _ => rfl)
  intro i _ h
  have ht := (inc_support (right_ne_zero_of_mul h)).2.2
  rw [t.property] at ht
  exact ⟨⟨i,ht⟩,mem_univ _,h,rfl⟩

theorem inc_anti (m : ℕ) (x y : X) :
    inc (m+1) x * inc m y = -(inc (m+1) y * inc m x) := by
  ext i j
  rw [Matrix.neg_apply,inc_twice,inc_twice]
  by_cases h : x = y
  · subst y; simp
  rw [eq_neg_of_add_eq_zero_left (bit_cross h true true), Matrix.neg_apply]

theorem pair_twice (m : ℕ) (x y : X) :
    pair (m+1) x * pair m y = pair (m+1) y * pair m x := by
  simp only [pair,← mul_kronecker_mul]
  rw [inc_anti m x y]
  ext; simp

theorem raise_pair (L : Finset X) (m : ℕ) (x : X) :
    up (m+1) L * pair m x = pair (m+1) x * up m L := by
  simp only [up,raise,Matrix.mul_sum,Matrix.sum_mul,Matrix.smul_mul,Matrix.mul_smul]
  exact sum_congr rfl fun y _ => by rw [pair_twice]

theorem next_ratio (h : Connected g U) (hs : Alternating g L)
    (hl : Lᶜ.card ≤ m) (hr : m+1 < L.card)
    (hu : UnitState g U M) (hv : UnitState g U N) (hw : UnitState g U P') (x : X) :
    localPair M N x / (rung L m:ℂ) = localPair N P' x / (rung L (m+1):ℂ) := by
  have hi := Nat.le_succ m
  have ha : 0 < rung L m := rung_pos hl (by omega)
  have hb := rung_pos (hl.trans hi) hr
  have ht := congrArg (fun R => star (flat P') ⬝ᵥ R *ᵥ flat M) (raise_pair L m x)
  simp only [← mulVec_mulVec] at ht
  rw [← inner_shift,rung_down h hs (hl.trans hi) hr hv hw,rung_up h hs hl (by omega) hu hv,
    star_smul,smul_dotProduct,Complex.star_def,Complex.conj_ofReal,mulVec_smul,
    dotProduct_smul,smul_eq_mul,smul_eq_mul] at ht
  rw [div_eq_div_iff (Complex.ofReal_ne_zero.mpr ha.ne') (Complex.ofReal_ne_zero.mpr hb.ne'),
    mul_comm,mul_comm (localPair N P' x)]
  exact ht

def port (h : Connected g U) {L : Finset X} (hl : Lᶜ.card < L.card) (x : X) :=
  localPair (h.vec (card_le_univ Lᶜ)) (h.vec (Nat.le_trans hl (card_le_univ L))) x /
    (rung L Lᶜ.card:ℂ)

theorem port_pos (h : Connected g U) (hl : Lᶜ.card < L.card) (x : X) : 0 < port h hl x :=
  div_pos (localPair_pos (hl.trans_le (card_le_univ _)) (h.unit _).positive
    (h.unit _).positive x) (by exact_mod_cast rung_pos le_rfl hl)

theorem ratio (h : Connected g U) (hs : Alternating g L)
    (hl : Lᶜ.card ≤ m) (hr : m < L.card)
    (hu : UnitState g U M) (hv : UnitState g U N) (x : X) :
    localPair M N x / (rung L m:ℂ) = port h (hl.trans_lt hr) x := by
  induction m,hl using Nat.le_induction with
  | base =>
    rw [(h.unit (card_le_univ _)).unique h (card_le_univ _) hu,
      (h.unit (hr.trans_le (card_le_univ _))).unique h (hr.trans_le (card_le_univ _)) hv]
    rfl
  | succ k hk ih =>
    have hn : k ≤ Fintype.card X := (show k ≤ L.card by omega).trans (card_le_univ _)
    rw [← next_ratio h hs hk hr (h.unit hn) hu hv]
    exact ih (by omega) (h.unit hn) hu

theorem pair_entry (h : Connected g U) (hs : Alternating g L)
    (hl : Lᶜ.card ≤ m) (hr : m < L.card)
    (hu : UnitState g U M) (hv : UnitState g U N) (x : X) :
    localPair M N x = port h (hl.trans_lt hr) x * (rung L m:ℂ) :=
  (div_eq_iff (Complex.ofReal_ne_zero.mpr (rung_pos hl hr).ne')).mp (ratio h hs hl hr hu hv x)

theorem port_sum (h : Connected g U) (hs : Alternating g L) (hl : Lᶜ.card < L.card) :
    ∑ x, color L x * port h hl x = 1 := by
  have ht := factor_eq h hs le_rfl hl (h.unit (card_le_univ _)) (h.unit (hl.trans_le (card_le_univ _)))
  rw [factor_sum] at ht
  simp only [port,← mul_div_assoc,← sum_div,ht]
  exact div_self (Complex.ofReal_ne_zero.mpr (rung_pos le_rfl hl).ne')


end Magnet

end Exciton
