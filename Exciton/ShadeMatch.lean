module

public import Exciton.Mutual

/-! The spectator sign cancels on all paired sectors. Number-preserving matrices cancel it on every sector. -/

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

def Matched (A : Mat (Fock X)) :=
  ∀ s r, A s r ≠ 0 → s.1.card = s.2.card ∧ r.1.card = r.2.card

omit [Fintype X] [DecidableEq X] in
theorem Matched.adj (h : Matched A) : Matched Aᴴ :=
  fun s r he => (h r s (by simpa using he)).symm

omit [Fintype X] [DecidableEq X] in
theorem shade_diagonal (s : Fock X) : shade Y s =
    diagonal (fun t : Fock Y => ((-1:ℂ)^t.1.card)^s.1.card *
      ((-1:ℂ)^t.2.card)^s.2.card) := by
  have hr (n : ℕ) : ((parity Y)^n).map (starRingEnd ℂ) = (parity Y)^n := by
    ext i j
    by_cases he : i = j <;> simp [parity,diagonal_pow,he]
  rw [shade,channel,hr,parity,diagonal_pow,diagonal_pow,diagonal_kronecker_diagonal]
  rfl

omit [Fintype X] [DecidableEq X] in
theorem counts_shade (h : Conserves counts D) (s : Fock X) : Commute (shade Y s) D := by
  show _ * _ = _ * _
  rw [shade_diagonal]
  ext i j
  rw [diagonal_mul,mul_diagonal,mul_comm]
  by_cases he : D i j = 0
  · simp [he]
  obtain ⟨hl,hr⟩ := Prod.mk.inj (h i j he)
  rw [hl,hr]

omit [Fintype X] [DecidableEq X] in
theorem Matched.compatible (ha : Matched A) (hd : Matched D) : Compatible A D := by
  intro s r hs
  have hr := (ha _ _ hs).2
  have hc (i : Fock Y) (he : i.1.card = i.2.card) :
      ((-1:ℂ)^i.1.card)^r.1.card * ((-1:ℂ)^i.2.card)^r.2.card = 1 := by
    rw [he,hr,← mul_pow,← mul_pow,neg_mul_neg,one_mul,one_pow,one_pow]
  show _ * _ = _ * _
  rw [shade_diagonal]
  ext i j
  rw [diagonal_mul,mul_diagonal]
  by_cases he : D i j = 0
  · simp [he]
  rw [hc i (hd _ _ he).1,hc j (hd _ _ he).2,one_mul,mul_one]


end Embed

end Exciton
