module

public import Exciton.ShipRegion

/-! Disjoint even algebras commute, including finite sums and thermal factors. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Embed

open Cold Weak Virtual Magnet Circuit
open scoped ComplexOrder ComplexConjugate Kronecker
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    {p : X → Z} {q : Y → Z} {u : X → Y}
    {A : Mat (Fock X)} {B C : Mat (Fock Z)} {D : Mat (Fock Y)}
variable {T : Type} [DecidableEq T] {j : Z → T} {s t : Finset T}

namespace Based

omit [DecidableEq T] in
theorem central (h : Based j s B) (he : ∀ {X : Type} [Fintype X] [DecidableEq X] {p : X → Z}
    (hp : Function.Injective p), RangeIn j s p → ∀ {A : Mat (Fock X)}, Regular A →
      Commute (ship hp A) C) : Commute B C := by
  induction h with
  | piece hp hi ha => exact he hp hi ha
  | one => exact Commute.one_left _
  | zero => exact Commute.zero_left _
  | plus _ _ hu hv => exact hu.add_left hv
  | times _ _ hu hv => exact hu.mul_left hv
  | coeff u _ hu => exact hu.smul_left u
  | heat _ hu => exact hu.exp_left

omit [DecidableEq T] in
theorem commute (h : Based j s B) (k : Based j t C) (hd : Disjoint s t) :
    Commute B C := by
  apply h.central
  intro X _ _ p hp hi A ha
  apply Commute.symm
  apply k.central
  intro Y _ _ q hq hk D hb
  exact (ha.apart hp hq hi hk hd hb).symm

omit [DecidableEq T] in
theorem mono (h : Based j s B) (hst : s ⊆ t) : Based j t B := by
  induction h with
  | piece hp hi ha => exact piece hp (fun x => hst (hi x)) ha
  | one => exact one
  | zero => exact zero
  | plus _ _ hu hv => exact hu.plus hv
  | times _ _ hu hv => exact hu.times hv
  | coeff u _ hu => exact hu.coeff u
  | heat _ hu => exact hu.heat

omit [DecidableEq T] in
theorem adj (h : Based j s B) : Based j s Bᴴ := by
  induction h with
  | piece hp hi ha =>
    rw [← ship_adj]
    exact piece hp hi (ha.imp Conserves.adj Matched.adj)
  | one => rw [conjTranspose_one]; exact one
  | zero => rw [conjTranspose_zero]; exact zero
  | plus _ _ hu hv => rw [conjTranspose_add]; exact hu.plus hv
  | times _ _ hu hv => rw [conjTranspose_mul]; exact hv.times hu
  | coeff u _ hu => rw [conjTranspose_smul]; exact hu.coeff _
  | heat _ hu => rw [← exp_conjTranspose]; exact hu.heat

omit [DecidableEq T] in
theorem real (h : Based j s B) (u : ℝ) : Based j s (u • B) := by
  rw [← Complex.coe_smul]
  exact h.coeff u

omit [DecidableEq T] in
theorem neg (h : Based j s B) : Based j s (-B) := by
  simpa using h.coeff (-1)

omit [DecidableEq T] in
theorem sub (h : Based j s B) (k : Based j s C) : Based j s (B-C) := by
  rw [sub_eq_add_neg]
  exact h.plus k.neg

omit [DecidableEq T] in
theorem sum {I : Type} (F : Finset I) {V : I → Mat (Fock Z)}
    (h : ∀ i ∈ F, Based j s (V i)) : Based j s (∑ i ∈ F, V i) := by
  classical
  induction F using Finset.induction_on with
  | empty => rw [sum_empty]; exact zero
  | @insert i F hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self ..)).plus (ih fun a ha => h a (mem_insert_of_mem ha))

end Based

end Embed

end Exciton
