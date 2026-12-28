module

public import Exciton.GaleSteel

/-! A long stack of disjoint axis translates for a separated family of balls. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}


theorem stride_dist (hm : m ≤ n) (hn : 2*n ≤ N i)
    (he : x + m • Torus.unit N i = y + n • Torus.unit N i) :
    distance y x = n-m := by
  have hs (j : ι) : x j - y j = ((n-m : ℕ) : ZMod (N j)) * Torus.unit N i j := by
    have hh := congrFun he j
    simp only [Pi.add_apply,Pi.smul_apply] at hh
    simp only [nsmul_eq_mul] at hh
    rw [Nat.cast_sub hm,sub_mul]
    linear_combination (norm := abel) hh
  unfold distance
  rw [sum_eq_single i]
  · rw [hs,Torus.unit,Pi.single_eq_same,mul_one,Plane.rad,ZMod.val_natCast_of_lt
      (by have := NeZero.pos (N i); omega : n-m < N i)]
    omega
  · intro j _ hj
    rw [hs,Torus.unit,Pi.single_eq_of_ne hj,mul_zero]
    simp [Plane.rad]
  simp

theorem stride_room (k : ℕ) :
    2*(10000*2^k*(3*rad (clock k)))+2*rad (clock k) < gap (clock k) := by
  let r := rad (clock k)
  have hr : 0 < r := rad_pos _
  have hh := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show k ≤ clock k by unfold clock; omega)
  have ht := Nat.mul_le_mul_right r hh
  have hz : r ≤ 2^k*r := Nat.le_mul_of_pos_left _ (by positivity)
  change 2*(10000*2^k*(3*r))+2*r < 10000000000*2^(clock k)*r
  nlinarith only [ht,hz,hr]

theorem stride_card {a : ι} {k : ℕ} (hN : gap (clock k) ≤ N a)
    (hX : ∀ x ∈ X, ∀ y ∈ X, distance y x ≤ 2*rad (clock k) ∨
      gap (clock k) ≤ distance y x + 2*rad (clock k)) :
    X.card * (10000*2^k) ≤ Fintype.card (Point N) := by
  let M := 10000*2^k
  let r := rad (clock k)
  let b (p : X × Fin M) : Point N := p.1.val + (p.2.val*(3*r)) • Torus.unit N a
  have aux (p q : X × Fin M) (hp : p.2.val ≤ q.2.val) (he : b p = b q) : p = q := by
    have hq : q.2.val*(3*r) ≤ M*(3*r) := Nat.mul_le_mul_right _ q.2.isLt.le
    have hm : 2*(M*(3*r))+2*r < gap (clock k) := stride_room k
    have hd := stride_dist (i:=a) (x:=p.1.val) (y:=q.1.val) (Nat.mul_le_mul_right (3*r) hp)
      (by omega) he
    have ht : p.2 = q.2 := by
      apply Fin.ext
      by_contra hn
      have hh := Nat.mul_le_mul_right (3*r) (show p.2.val+1 ≤ q.2.val by omega)
      rw [Nat.add_mul,one_mul] at hh
      have hr : 0 < r := rad_pos _
      have hc := hX _ p.1.property _ q.1.property
      change distance _ _ ≤ 2*r ∨ _ ≤ distance _ _ + 2*r at hc
      omega
    apply Prod.ext _ ht
    unfold b at he
    rw [ht] at he
    exact Subtype.ext (add_right_cancel he)
  have hi : Function.Injective b := by
    intro p q he
    rcases le_total p.2.val q.2.val with h|h
    · exact aux p q h he
    exact (aux q p h he.symm).symm
  simpa only [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin] using
    Fintype.card_le_of_injective b hi

end Exciton.Boreas.Vortex
