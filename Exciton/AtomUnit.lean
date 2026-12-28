module

public import Exciton.GridArrows
public import Exciton.SpinLaw
public import Exciton.Polar

/-! The normalized one-site ground vectors in both admissible number sectors. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Atom
set_option synthInstance.maxSize 512

open Torus Magnet Cold Embed Spread Weak Virtual
open scoped ComplexOrder ComplexConjugate Kronecker MatrixOrder
variable {E R : Type} [Fintype E] [Fintype R] {g : Net Unit E} {f : Net Unit R} {U : ℝ}
  {n m : ℕ}

instance fixed_small (n : ℕ) : Subsingleton (Fixed Unit n) where
  allEq x y := by
    have hx := x.property
    have hy := y.property
    by_cases h : n = 0
    · apply Subtype.ext
      rw [card_eq_zero.mp (hx.trans h),card_eq_zero.mp (hy.trans h)]
    have h₁ : x.val = univ := eq_univ_of_card _ (by
      rw [Fintype.card_unit]
      have hh := card_le_univ x.val
      rw [Fintype.card_unit] at hh
      omega)
    have h₂ : y.val = univ := eq_univ_of_card _ (by rw [hy,← hx,h₁,card_univ])
    exact Subtype.ext (h₁.trans h₂.symm)

theorem one_state (h : Connected g U) (hn : n ≤ Fintype.card Unit) :
    h.vec hn = 1 := by
  let : Nonempty (Fixed Unit n) := fixed_nonempty hn
  let : Unique (Fixed Unit n) := uniqueOfSubsingleton (Classical.arbitrary _)
  let : Unique (Fixed Unit n × Fixed Unit n) := uniqueOfSubsingleton (default,default)
  let A := h.vec hn
  have hh : 0 < A default default := by
    have he : 0 < A.trace := (h.unit hn).positive.trace_pos
    simpa [Matrix.trace] using he
  have ht := (h.unit hn).unit
  change star (flat A) ⬝ᵥ flat A = 1 at ht
  rw [dotProduct,Fintype.sum_unique] at ht
  change star (A default default) * A default default = 1 at ht
  have hr : star (A default default) = A default default :=
    Complex.ext (by simp) (by simp [← hh.le.2])
  rw [hr,← sq] at ht
  have hk := (sq_eq_one_iff.mp ht).resolve_right (by
    intro he
    rw [he] at hh
    exact not_lt_of_ge (by norm_num) hh)
  ext i j
  rw [Subsingleton.elim i default,Subsingleton.elim j default, Matrix.one_apply_eq]
  exact hk

theorem probe_val (n : ℕ) : O n () () = (n:ℂ) • (1 : Mat (Fixed Unit n)) := by
  simpa using number_sum (X:=Unit) n

end Atom

end Exciton
