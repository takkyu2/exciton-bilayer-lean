module

public import Exciton.ExtraSign

/-! Embedding a product of two local operators exactly when the right string commutes on the left support. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Embed

open Cold Weak Virtual Magnet Circuit
open scoped ComplexOrder ComplexConjugate Kronecker
variable {X Y Z E R : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [Fintype E] [Fintype R]
    {p : X → Z} {q : Y → Z} {x x' : X} {y y' : Y} {z z' : Z}
    {g : Net X E} {f : Net Y R} {m n : ℕ} {U γ : ℝ}
    {L : Finset X} {O' : Finset Y} {C : Matrix X Y ℂ}
variable {e : X ⊕ Y ≃ Z} {M : Change X Y Z}

variable {δ θ : ℝ} {N : Major X Y} {s : X ⊕ Y → Z}
variable {V W S T : View X Z} {A : Mat (Fock X)} {B : Mat (Fock Z)}
variable {K K' : Change X Y Z} {D : Mat (Fock Y)}
variable {F : Matrix (Both X Y) (Fock Z) ℂ}
variable {B' : Mat (Fock Z)}

def Compatible (A : Mat (Fock X)) (D : Mat (Fock Y)) :=
  ∀ s r, A s r ≠ 0 → Commute (shade Y r) D

omit [Fintype Z] [Fintype X] [Fintype Y] [DecidableEq Z] [DecidableEq X] [DecidableEq Y] in
theorem right_ext {G : Matrix (Both X Y) (Fock Z) ℂ}
    (h : ∀ s, rightSlice F s = rightSlice G s) : F = G := by
  ext i j
  obtain ⟨⟨s,r⟩,rfl⟩ := (shuffle X Y).symm.surjective i
  exact congrArg (fun M => M r j) (h s)

theorem pair_through (h : TwoRead p q K) (k : TwoRead p q K')
    (ha : Delivers p A B) (hd : Delivers q D B') (hc : Compatible A D) :
    Through (channel K K') (lace A D) (B*B') := by
  rw [Through,← Matrix.mul_assoc,← to_first h k ha,pad]
  apply right_ext
  intro s
  rw [right_mul,lace_eval,lace_eval,Matrix.sum_mul]
  refine sum_congr rfl fun r _ => ?_
  rw [Matrix.one_mul,Matrix.smul_mul]
  by_cases he : A s r = 0
  · simp only [he,zero_smul]
  rw [to_second h k hd (hc s r he)]

def PairView (p : X → Z) (q : Y → Z) (F : Matrix (Both X Y) (Fock Z) ℂ) :=
  ∃ K K' : Change X Y Z, TwoRead p q K ∧ TwoRead p q K' ∧ F = channel K K'

theorem PairView.takes (h : PairView p q F) (hp : Function.Injective p)
    (hq : Function.Injective q) (hc : Compatible A D) :
    Through F (lace A D) (ship hp A * ship hq D) := by
  obtain ⟨K,K',hk,hk',rfl⟩ := h
  exact pair_through hk hk' (shipped hp A) (shipped hq D) hc


end Embed

end Exciton
