module

public import Exciton.PoleTerm
public import Exciton.PoleSandwich

/-! The full interference sum as a trace on the one-body zero levels. -/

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


def restricted (g : Net X E) (f : Net Y R) (C : Matrix X Y ℂ) := zeroBand g * C * zeroBand f

omit [DecidableEq X] [DecidableEq Y] in
theorem sum_blocks {M : Type} [AddCommMonoid M] (w : X → Y → X → Y → M) :
    (∑ x, ∑ y, ∑ u, ∑ v, w x y u v) = ∑ u, ∑ v, ∑ x, ∑ y, w x y u v := by
  simpa only [Fintype.sum_prod_type] using
    (Finset.sum_comm (s := univ) (t := univ) (f := fun p q : X × Y => w p.1 p.2 q.1 q.2))

theorem crossing_trace (g : Net X E) (f : Net Y R) (C B : Matrix X Y ℂ) :
    crossingSum g f C B = (restricted g f C * Bᴴ).trace := by
  rw [crossingSum,sum_blocks]
  simp only [trace,diag_apply,restricted,Matrix.mul_apply,Finset.sum_mul,conjTranspose_apply]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by rw [Complex.star_def]; ring

theorem narrow_invisible (hs : Alternating g L) (hr : Minimal g L)
    (ks : Alternating f O') (kr : Minimal f O') (hC : restricted g f C = 0) :
    (narrow g f C)ᴴ * joinedPack g f L.card O'ᶜ.card = 0 := by
  apply Matrix.conjTranspose_mul_self_eq_zero.mp
  rw [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,← Matrix.mul_assoc (narrow g f C),
    narrow_value hs hr ks kr,crossing_trace,hC,Matrix.zero_mul,trace_zero,zero_smul,Matrix.mul_zero]

theorem narrow_same (hs : Alternating g L) (hr : Minimal g L)
    (ks : Alternating f O') (kr : Minimal f O') (he : restricted g f C = restricted g f B') :
    (liftField (narrow g f C))ᴴ * twice (joinedPack g f L.card O'ᶜ.card) =
    (liftField (narrow g f B'))ᴴ * twice (joinedPack g f L.card O'ᶜ.card) := by
  have hh : restricted g f (C-B') = 0 := by
    rw [restricted,Matrix.mul_sub,Matrix.sub_mul,sub_eq_zero]; exact he
  have ht := twice_zero (narrow_invisible hs hr ks kr hh)
  have hc : narrow g f (C-B') = narrow g f C - narrow g f B' := by
    simp only [narrow,Matrix.sub_apply,sub_smul,sum_sub_distrib]
  rwa [← lift_adj,hc,lift_sub,conjTranspose_sub,Matrix.sub_mul,sub_eq_zero] at ht

end Fermi

end Exciton
