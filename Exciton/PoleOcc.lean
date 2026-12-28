module

public import Exciton.PoleMode
public import Exciton.PoleMass

/-! Local occupations and off-diagonal contractions at the saturated endpoints. -/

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


theorem full_local (hs : Alternating g L) (hr : Minimal g L) (x : X) :
    localOcc g x * packed g L.card = weightAt g x • packed g L.card := by
  have ht := lowMode_eq g x
  rw [eq_sub_of_add_eq' ht,Matrix.sub_mul,Matrix.mul_assoc,full_mode hs hr,
    Matrix.mul_zero,sub_zero,Matrix.smul_mul,Matrix.one_mul]

theorem empty_local (hs : Alternating g L) (hr : Minimal g L) (x : X) :
    localOcc g x * packed g Lᶜ.card = 0 := by
  rw [localOcc,Matrix.mul_assoc,empty_mode hs hr,Matrix.mul_zero]

theorem full_pair (hs : Alternating g L) (hr : Minimal g L) (x y : X) :
    lowMode g x * (lowMode g y)ᴴ * packed g L.card =
      zeroBand g y x • packed g L.card := by
  have ht := low_car g y x
  rw [eq_sub_of_add_eq' ht,Matrix.sub_mul,Matrix.mul_assoc,full_mode hs hr,
    Matrix.mul_zero,sub_zero,Matrix.smul_mul,Matrix.one_mul]

theorem empty_pair (hs : Alternating g L) (hr : Minimal g L) (x y : X) :
    (lowMode g x)ᴴ * lowMode g y * packed g Lᶜ.card =
      zeroBand g x y • packed g Lᶜ.card := by
  have ht := low_car g x y
  rw [eq_sub_of_add_eq ht,Matrix.sub_mul,Matrix.mul_assoc,empty_mode hs hr,
    Matrix.mul_zero,sub_zero,Matrix.smul_mul,Matrix.one_mul]

theorem diff_kill (h : A * B = a • B) :
    diff A * channel B B = 0 := by
  rw [diff,Matrix.sub_mul,channel_mul,channel_mul,Matrix.one_mul,h,
    channel_real_l,channel_real_r,sub_self]

theorem full_deviation (hs : Alternating g L) (hr : Minimal g L) (x : X) :
    deviation g x * channel (packed g L.card) (packed g L.card) = 0 :=
  diff_kill (full_local hs hr x)

theorem empty_deviation (hs : Alternating g L) (hr : Minimal g L) (x : X) :
    deviation g x * channel (packed g Lᶜ.card) (packed g Lᶜ.card) = 0 :=
  diff_kill (a:=0) (by rw [empty_local hs hr,zero_smul])

end Fermi

end Exciton
