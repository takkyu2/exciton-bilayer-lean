module

public import Exciton.RidgePrice
public import Exciton.RidgeStep

/-! Summing the local recurrences without charging a factor at each radius. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas
set_option backward.isDefEq.respectTransparency false

open Torus Glaze
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s h m n : ℕ} {A : ι → ℝ} {u v : Point N → ℝ}

variable {p q w : Wind N} {k : Slot ι} {S T : Finset (Point N)}
    {X Y Z : Wind N →ₗ[ℝ] Wind N} {l b : List (Wind N)}

variable {F : ℕ → Finset (Point N)} {α β γ : ℝ} {a : ι}


def Stack (o : Point N) (a : ι) (S : Finset (Point N)) (F : ℕ → Finset (Point N)) (n : ℕ) :=
  ∀ j < n, ∃ h r, Ledge o a S (F j) (F (j+1)) h r

theorem Stack.prev (g : Stack o a S F (n+1)) : Stack o a S F n :=
  fun _ hj => g _ (Nat.lt_succ_of_lt hj)

theorem Stack.bound (g : Stack o a S F n) (hc : Coeff A) (hq : Patch A S l) (p : Wind N) :
    extra F n (cov l p) ≤ 12 * extra F n p + 6 * part (F n) p + part (F n) (cov l p) / 4 := by
  induction n with
  | zero =>
    rw [extra_zero,extra_zero]
    linarith only [part_nn (F 0) p,part_nn (F 0) (cov l p)]
  | succ n ih =>
    obtain ⟨_,_,hh⟩ := g n (Nat.lt_succ_self _)
    rw [extra_succ,extra_succ]
    linarith only [ih g.prev,hh.step hc hq p,part_nn (F (n+1)) p,part_nn (F (n+1)) (cov l p)]

def Nest (o : Point N) (a : ι) (S : Finset (Point N)) (F : ℕ → Finset (Point N)) (n : ℕ) :=
  ∀ j < n, ∃ h r, Ledge o a S (F j) (F (j+1)) h r ∧ ball o r ⊆ S

theorem Nest.bound (g : Nest o a S F n) (hc : Coeff A) (hp : Calm A S p) :
    extra F n p ≤ part (F n) p := by
  induction n with
  | zero => rw [extra_zero]; exact part_nn ..
  | succ n ih =>
    have gn : Nest o a S F n := fun _ hj => g _ (Nat.lt_succ_of_lt hj)
    obtain ⟨_,_,hh,hs⟩ := g n (Nat.lt_succ_self _)
    rw [extra_succ]
    linarith only [ih gn,hh.harm hc (fun x hx => hp x (hs hx)),part_nn (F n) p]

end Exciton.Boreas
