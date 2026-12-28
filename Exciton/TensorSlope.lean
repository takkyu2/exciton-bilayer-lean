module

public import Exciton.TensorReturn
public import Exciton.TensorValue

/-! The exact finite-difference flux of the two-point function along the canonical multiplet. -/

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

def slope (g : Net X E) (U : ℝ) (L : Finset X) (m : ℕ) (x y : X) :=
  ((m:ℂ)+1-Lᶜ.card)*(L.card-(m:ℂ))*(cross g m U x y - cross g (m+1) U x y)

theorem mix_value (h : Connected g U) (hs : Alternating g L) (hx : x ∈ L) (hy : y ∈ L)
    (hl : Lᶜ.card ≤ m) (hr : m < L.card)
    (hu : UnitState g U M) (hv : UnitState g U N) :
    star (flat N) ⬝ᵥ mixed m x y *ᵥ flat M =
      (rung L m:ℂ)*(cross g m U x y - cross g (m+1) U x y) := by
  have ha := hr.le.trans (card_le_univ _)
  have hb : m+1 ≤ Fintype.card X := hr.trans_le (card_le_univ _)
  rw [← trans_change m hx hy,sub_mulVec,dotProduct_sub,← mulVec_mulVec,← inner_shift,
    rung_down h hs hl hr hu hv,← mulVec_mulVec,rung_up h hs hl hr hu hv,
    star_smul,smul_dotProduct,Complex.star_def,Complex.conj_ofReal,mulVec_smul,
    dotProduct_smul,smul_eq_mul,smul_eq_mul,← mul_sub,
    ← cross_value h ha hu,← cross_value h hb hv]
  rfl

theorem mix_next (h : Connected g U) (hs : Alternating g L) (hx : x ∈ L) (hy : y ∈ L)
    (hl : Lᶜ.card ≤ m) (hr : m ≤ L.card) (hu : UnitState g U M) :
    readAt M ((up m L)ᴴ * mixed m x y) = slope g U L m x y := by
  rw [readAt,← mulVec_mulVec,← inner_swap]
  rcases hr.eq_or_lt with rfl|hr
  · rw [top_weight h hs hl le_rfl (card_le_univ _) hu.first,star_zero,zero_dotProduct,
      slope,sub_self,mul_zero,zero_mul]
  have hn : m+1 ≤ Fintype.card X := hr.trans_le (card_le_univ _)
  rw [rung_up h hs hl hr hu (h.unit hn),star_smul,smul_dotProduct,Complex.star_def,
    Complex.conj_ofReal,smul_eq_mul,mix_value h hs hx hy hl hr hu (h.unit hn),
    ← mul_assoc,← sq,rung_sq hl hr,slope]

theorem mix_back (h : Connected g U) (hs : Alternating g L) (hx : x ∈ L) (hy : y ∈ L)
    (hl : Lᶜ.card ≤ m) (hr : m < L.card) (hv : UnitState g U N) :
    readAt N (mixed m x y * (up m L)ᴴ) = slope g U L m x y := by
  have hn := hr.le.trans (card_le_univ _)
  rw [readAt,← mulVec_mulVec,rung_down h hs hl hr (h.unit hn) hv,
    mulVec_smul,dotProduct_smul,smul_eq_mul,mix_value h hs hx hy hl hr (h.unit hn) hv,
    ← mul_assoc,← sq,rung_sq hl hr,slope]

end Magnet

end Exciton
