module

public import Exciton.LocalTrace
public import Exciton.Mutual

/-! Consistency of successive embeddings of a local Fock algebra. -/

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

theorem Reads.nest {V : View X Y} {W : View Y Z} (h : Reads u V) (k : Reads q W) :
    Reads (q ∘ u) (V * W) :=
  fun a b => in_order (h a b) (k (u a) b)

theorem inside_ship (hu : Function.Injective u) (hq : Function.Injective q)
    (A : Mat (Fock X)) :
    ship hq (ship hu A) = ship (hq.comp hu) A := by
  apply ship_eq
  intro V W hV hW
  obtain ⟨M,h⟩ := place_exists (splitAtMap hu)
  have hh (s : Fock (Rest u)) : Through (pull M s * channel V W) A (ship (hq.comp hu) A) := by
    rw [pull_rows,channel_mul]
    exact shipped _ _ _ _ ((h.row _).nest hV) ((h.row _).nest hW)
  have hk (s : Fock (Rest u)) : Through (pull M s) A (ship hu A) := by
    rw [pull_rows]
    exact shipped _ _ _ _ (h.row _) (h.row _)
  have he (s : Fock (Rest u)) :
      ((pull M s)ᴴ * pull M s) * (ship hu A * channel V W) =
      ((pull M s)ᴴ * pull M s) * (channel V W * ship (hq.comp hu) A) := by
    rw [Matrix.mul_assoc,Matrix.mul_assoc (pull M s)ᴴ,← Matrix.mul_assoc (pull M s),
      ← hk s,Matrix.mul_assoc A,hh s,Matrix.mul_assoc (pull M s)]
  have ht := Finset.sum_congr (s₁:=univ) rfl fun s _ => he s
  rw [← Matrix.sum_mul,← Matrix.sum_mul,h.pull_total,Matrix.one_mul,Matrix.one_mul] at ht
  exact ht

theorem ship_exp (hp : Function.Injective p) (A : Mat (Fock X)) :
    ship hp (exp A) = exp (ship hp A) :=
  ship_eq hp fun _ _ h k => (shipped hp A _ _ h k).exp

end Embed

end Exciton
