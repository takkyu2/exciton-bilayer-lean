module

public import Exciton.BorealLap

/-! A coordinate plane through a specified lattice site, including short periodic directions. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}


def sliceAt (z : Point N) (i j : ι) (x : Point N) :=
  ∀ k, k ≠ i → k ≠ j → x k = z k

omit [∀ i, NeZero (N i)] [Fintype ι] in
theorem slice_move (z x : Point N) (i j a : ι) (ha : a = i ∨ a = j) :
    sliceAt z i j (x - Torus.unit N a) ↔ sliceAt z i j x := by
  have he (k : ι) (hi : k ≠ i) (hj : k ≠ j) :
      (x - Torus.unit N a) k = x k := by
    have h : k ≠ a := by rcases ha with rfl|rfl <;> assumption
    simp [Torus.unit,Pi.single_eq_of_ne h]
  exact ⟨fun h k a b => (he k a b).symm.trans (h k a b),
    fun h k a b => (he k a b).trans (h k a b)⟩

open Classical in
def disc (o z : Point N) (i j : ι) (r : ℕ) :=
  (ball o r).filter (sliceAt z i j)

theorem disc_iff : x ∈ disc o z i j r ↔ distance o x ≤ r ∧ sliceAt z i j x := by
  classical
  simp [disc,mem_ball]

omit [DecidableEq ι] in
theorem axis_band (h : distance o x ≤ r) (i : ι) : x i - o i ∈ Plane.band (N i) r :=
  mem_filter.mpr ⟨mem_univ _,(single_le_sum (f:=fun j => Plane.rad (x j-o j))
    (fun _ _ => Nat.zero_le _) (mem_univ i)).trans h⟩

theorem disc_card (o z : Point N) (i j : ι) (r : ℕ) :
    (disc o z i j r).card ≤ (2*r+1)^2 := by
  let g (x : Point N) := (x i - o i,x j - o j)
  have h : (disc o z i j r).card ≤ (Plane.band (N i) r ×ˢ Plane.band (N j) r).card := by
    apply card_le_card_of_injOn g
    · intro x hx
      exact mem_product.mpr ⟨axis_band (disc_iff.mp hx).1 i,axis_band (disc_iff.mp hx).1 j⟩
    intro x hx y hy hxy
    obtain ⟨ha,hb⟩ := Prod.mk.inj hxy
    funext k
    by_cases hk : k = i
    · subst k
      simpa using congrArg (· + o i) ha
    by_cases hj : k = j
    · subst k
      simpa using congrArg (· + o j) hb
    exact ((disc_iff.mp hx).2 k hk hj).trans ((disc_iff.mp hy).2 k hk hj).symm
  rw [card_product] at h
  rw [sq]
  exact h.trans (Nat.mul_le_mul (Plane.band_card _ _) (Plane.band_card _ _))

end Exciton.Boreas.Vortex
