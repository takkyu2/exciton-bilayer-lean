module

public import Exciton.PoleBridge

/-! The two-contact contraction includes all distinct contact pairs. -/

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


def joinedPack (g : Net X E) (f : Net Y R) (m n : ℕ) := packed g m ⊗ₖ packed f n

theorem narrow_up (hs : Alternating g L) (hr : Minimal g L)
    (f : Net Y R) (n : ℕ) (C : Matrix X Y ℂ) :
    narrow g f C * joinedPack g f L.card n = 0 := by
  simp only [narrow,narrowBit,joinedPack,Finset.sum_mul,Matrix.smul_mul,← mul_kronecker_mul]
  have he (x : X) : lowMode g x * parity X * packed g L.card = 0 := by
    rw [← neg_eq_iff_eq_neg.mpr (low_parity g x),Matrix.neg_mul,Matrix.mul_assoc,
      full_mode hs hr,Matrix.mul_zero,neg_zero]
  simp only [he,zero_kronecker,smul_zero,sum_const_zero]

theorem narrow_down (ks : Alternating f O') (kr : Minimal f O')
    (g : Net X E) (m : ℕ) (C : Matrix X Y ℂ) :
    (narrow g f C)ᴴ * joinedPack g f m O'.card = 0 := by
  simp only [narrow,narrowBit,joinedPack,conjTranspose_sum,conjTranspose_smul,
    conjTranspose_kronecker,conjTranspose_conjTranspose,Finset.sum_mul,Matrix.smul_mul,
    ← mul_kronecker_mul,full_mode ks kr,kronecker_zero,smul_zero,sum_const_zero]

theorem narrow_pair (hs : Alternating g L) (hr : Minimal g L)
    (ks : Alternating f O') (kr : Minimal f O') (x u : X) (y v : Y) :
    narrowBit g f x y * (narrowBit g f u v)ᴴ * joinedPack g f L.card O'ᶜ.card =
      (zeroBand g u x * zeroBand f y v) • joinedPack g f L.card O'ᶜ.card := by
  simp only [narrowBit,joinedPack,conjTranspose_kronecker,conjTranspose_conjTranspose,
    conjTranspose_mul,parity_adj,← mul_kronecker_mul,Matrix.mul_assoc (lowMode g x) (parity X),
    ← Matrix.mul_assoc (parity X) (parity X),parity_sq,Matrix.one_mul,
    empty_pair ks kr,full_pair hs hr,smul_kronecker,kronecker_smul,smul_smul]
  rw [mul_comm]

def crossingSum (g : Net X E) (f : Net Y R) (C B : Matrix X Y ℂ) :=
  ∑ x, ∑ y, ∑ u, ∑ v, C x y * (conj (B u v) * (zeroBand g u x * zeroBand f y v))

theorem narrow_value (hs : Alternating g L) (hr : Minimal g L)
    (ks : Alternating f O') (kr : Minimal f O') (C B : Matrix X Y ℂ) :
    narrow g f C * (narrow g f B)ᴴ * joinedPack g f L.card O'ᶜ.card =
    crossingSum g f C B • joinedPack g f L.card O'ᶜ.card := by
  simp only [narrow,conjTranspose_sum,conjTranspose_smul,Complex.star_def]
  rw [Finset.sum_mul,Finset.sum_mul,crossingSum,Finset.sum_smul]
  refine sum_congr rfl fun x _ => ?_
  rw [Finset.sum_mul,Finset.sum_mul,Finset.sum_smul]
  refine sum_congr rfl fun y _ => ?_
  simp only [Finset.mul_sum,Finset.sum_mul,Matrix.mul_smul,Matrix.smul_mul,narrow_pair hs hr ks kr,
    Finset.sum_smul,smul_smul]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  rw [mul_comm _ (C x y),mul_assoc]

end Fermi

end Exciton
