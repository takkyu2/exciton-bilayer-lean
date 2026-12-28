module

public import Exciton.PoleLaw

/-! Absence of zero-mode amplitude on the smaller sublattice implies exactly minimal nullity. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Fermi

open Cold Weak Magnet Virtual Circuit
open scoped ComplexOrder ComplexConjugate MatrixOrder Kronecker
variable {X I J E : Type} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype E] {g : Net X E} {L : Finset X}
    {x y z : X} {U t b γ a : ℝ} {A B C P : Mat I} {K M N : Mat (Finset X)} {H : Mat (Fock X)}

open Thermal
variable {m n k : ℕ} {D : Mat (Fock X)}

variable {Y R : Type} [Fintype Y] [DecidableEq Y] [Fintype R]
    {f : Net Y R} {O' : Finset Y} {C B' : Matrix X Y ℂ} {Q : Mat (Both X Y)}

variable {B₀ C₀ : Matrix X Y ℂ} {r s : ℝ}


theorem signed_trace_zero (h : A.IsHermitian) (hb : A*B = -(B*A)) :
    (B*green h*A).trace = 0 := by
  have hc : Commute (green h) A := diagFun_commutes h (·⁻¹) (Commute.refl A)
  have he : (B*green h*A).trace = -(B*green h*A).trace := by
    calc
      _ = (A * (B * green h)).trace := trace_mul_comm _ _
      _ = _ := by
        rw [← Matrix.mul_assoc,hb,Matrix.neg_mul,Matrix.mul_assoc,← hc.eq,
          ← Matrix.mul_assoc,trace_neg]
  linear_combination he / 2

theorem trace_zeroBand (g : Net X E) :
    (zeroBand g).trace.re = ∑ x, weightAt g x := by
  rw [trace,Complex.re_sum]
  rfl

theorem trace_color (L : Finset X) :
    (diagonal (color L)).trace = (L.card:ℂ) - Lᶜ.card := by
  rw [trace_diagonal,← Finset.sum_add_sum_compl L]
  have hl : ∑ x ∈ L, color L x = (L.card:ℂ) := by
    calc
      _ = ∑ _x ∈ L, (1:ℂ) := sum_congr rfl fun x hx => by simp [color,hx]
      _ = _ := by simp
  have hr : ∑ x ∈ Lᶜ, color L x = -(Lᶜ.card:ℂ) := by
    calc
      _ = ∑ _x ∈ Lᶜ, (-1:ℂ) := sum_congr rfl fun x hx => by simp [color,mem_compl.mp hx]
      _ = _ := by simp
  rw [hl,hr,sub_eq_add_neg]

theorem minimal_of_support (hs : Alternating g L)
    (hz : ∀ x, x ∉ L → ∀ y, zeroBand g x y = 0) : Minimal g L := by
  have ht : diagonal (color L) * zeroBand g = zeroBand g := by
    ext i j
    by_cases hi : i ∈ L
    · simp [color,hi]
    simp [diagonal_mul,hz i hi]
  have he : (zeroBand g).trace = (L.card:ℂ) - Lᶜ.card := by
    calc
      _ = (diagonal (color L) * zeroBand g).trace := by rw [ht]
      _ = _ := by
        rw [zeroBand,nullProj,Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,
          trace_sub,signed_trace_zero (hopping_adj _) (chiral hs),sub_zero,trace_color]
  rw [Minimal,← trace_zeroBand,he]
  simp

end Fermi

end Exciton
