module

public import Exciton.LocalPair

/-! The actual ladder action in the positive phase convention has the positive square root coefficient. -/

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

def factor (L : Finset X) (M : Mat (Fixed X m)) (N : Mat (Fixed X (m+1))) :=
  star (flat N) ⬝ᵥ up m L *ᵥ flat M

def rung (L : Finset X) (m : ℕ) :=
  Real.sqrt (((m:ℝ)+1-Lᶜ.card)*(L.card-(m:ℝ)))

theorem rung_pos (hl : Lᶜ.card ≤ m) (hr : m < L.card) : 0 < rung L m := by
  have ht : (Lᶜ.card:ℝ) < m+1 := by exact_mod_cast (Nat.lt_succ_of_le hl)
  have hu : (m:ℝ) < L.card := by exact_mod_cast hr
  exact Real.sqrt_pos.mpr (mul_pos (sub_pos.mpr ht) (sub_pos.mpr hu))

theorem rung_sq (hl : Lᶜ.card ≤ m) (hr : m < L.card) :
    (rung L m:ℂ)^2 = ((m:ℂ)+1-Lᶜ.card)*(L.card-(m:ℂ)) := by
  have ht : (Lᶜ.card:ℝ) < m+1 := by exact_mod_cast (Nat.lt_succ_of_le hl)
  have hu : (m:ℝ) < L.card := by exact_mod_cast hr
  rw [rung,← Complex.ofReal_pow,Real.sq_sqrt (mul_pos (sub_pos.mpr ht) (sub_pos.mpr hu)).le]
  push_cast; rfl

theorem factor_sum (L : Finset X) (M : Mat (Fixed X m)) (N : Mat (Fixed X (m+1))) :
    factor L M N = ∑ x, color L x * localPair M N x := by
  simp only [factor,up,raise,sum_mulVec,smul_mulVec,dotProduct_sum,dotProduct_smul,
    smul_eq_mul,localPair]

variable (h : Connected g U) (hs : Alternating g L)
    (hl : Lᶜ.card ≤ m) (hr : m < L.card) (hu : UnitState g U M) (hv : UnitState g U N)
include h hs hl hr hu hv

theorem factor_up : up m L *ᵥ flat M = factor L M N • flat N := by
  have he := through_vec (raise_intertwines h.proper hs m U) hu.first
  rw [← adjacent_energy h hs hl hr] at he
  exact (hv.component h (hr.trans_le (card_le_univ _)) he).symm

theorem factor_pos : 0 < factor L M N := by
  have hm : m+1 ≤ Fintype.card X := hr.trans_le (card_le_univ _)
  have ht := inner_swap (R := up m L) (u := flat M) (w := seed (m+1) L)
  rw [factor_up h hs hl hr hu hv,seed_down hr,star_smul,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,smul_eq_mul] at ht
  have hp := seed_positive hm hv.positive L
  have he := (eq_div_iff hp.ne').mpr ht
  have hn : 0 < (m:ℂ)+1-Lᶜ.card :=
    sub_pos.mpr (by exact_mod_cast (Nat.lt_succ_of_le hl))
  have hr' := div_pos (mul_pos hn (seed_positive ((Nat.le_succ m).trans hm) hu.positive L)) hp
  rw [← he] at hr'
  simp [Complex.pos_iff] at hr'
  exact Complex.pos_iff.mpr ⟨hr'.1,hr'.2.symm⟩

theorem factor_down : (up m L)ᴴ *ᵥ flat N = factor L M N • flat M := by
  have he := through_vec (through_adjoint (raise_intertwines h.proper hs m U)
    (H_hermitian ..) (H_hermitian ..)) hv.first
  rw [adjacent_energy h hs hl hr] at he
  rw [← hu.component h (hr.le.trans (card_le_univ _)) he,← inner_swap,
    factor_up h hs hl hr hu hv,star_smul,smul_dotProduct,hv.unit,smul_eq_mul,mul_one]
  have ht := (factor_pos h hs hl hr hu hv).le
  rw [show star (factor L M N) = factor L M N from Complex.ext (by simp) (by simp [← ht.2])]

theorem factor_eq : factor L M N = (rung L m:ℂ) := by
  have ht := reverse_casimir h hs hl hr _ hu.first
  rw [← mulVec_mulVec,factor_up h hs hl hr hu hv,mulVec_smul,factor_down h hs hl hr hu hv,
    smul_smul,← sq,← rung_sq hl hr] at ht
  have he := smul_left_injective ℂ hu.vector ht
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h₁|h₁
  · exact h₁
  have hp : (0:ℂ) < rung L m := by exact_mod_cast rung_pos hl hr
  exact ((factor_pos h hs hl hr hu hv).not_ge (by rw [h₁]; exact neg_nonpos.mpr hp.le)).elim

theorem rung_up : up m L *ᵥ flat M = (rung L m:ℂ) • flat N := by
  rw [factor_up h hs hl hr hu hv,factor_eq h hs hl hr hu hv]

theorem rung_down : (up m L)ᴴ *ᵥ flat N = (rung L m:ℂ) • flat M := by
  rw [factor_down h hs hl hr hu hv,factor_eq h hs hl hr hu hv]

end Magnet

end Exciton
