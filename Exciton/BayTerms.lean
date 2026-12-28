module

public import Exciton.BaySum
public import Exciton.RealReturns
public import Exciton.AtomGraph
public import Exciton.CoupledTwist

/-! Cell terms, border terms and reservoir terms after insertion in the full spin array. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Atlas
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000

open Grove Grove.Fan
variable {d : Bool} {s r : ℕ} [NeZero s] [NeZero r] {i j : ℕ} {b u : Bool}

variable {a a' : Arm d} {k k' : Fin (len s r)} {j₀ j₁ : Fin (2*r)}
  {p q : Spot} {t v : ℤ} {x y : Wood d s r}

open Torus
variable {i₀ i₁ : Axis d}

variable {c c' : Full d s r} {a₀ a₁ : Cell d s r}

open Magnet Cold Embed Spread
variable {U w : ℝ} {h : Wide s r} {hu : 0 < U} {hw : 0 < w}
  {e f : Duo d s r} {l : Lone d s r}

variable {m n : Twig d s r} {j₁' : Plot d s r}

variable {i₂ : Axis d}

open Fermi Virtual

variable {N : Axis d → ℕ} [∀ i, NeZero (N i)] {o o' o₀ o₁ : Point N}
    {l' : Lone d s r}

variable {v₀ v₁ : Channel s r N} {z₀ z₁ : SmallEdge d s r}
    {a₂ a₃ : Place s r N}

variable {j₂ : BayPair h hu hw N} {g₀ : BayEdge h hu hw N} {hN : ∀ i, 3 ≤ N i}

theorem shift_real (h : Wide s r) (hu : 0 < U) (hw : 0 < w) (hN : ∀ i, 3 ≤ N i) :
    star (chargeShift h hu hw hN) = chargeShift h hu hw hN := by
  simp only [chargeShift,Layout.closedPart,Complex.star_def,map_sum,Layout.closedCost,closed_real]

abbrev treePlace (s r : ℕ) (o : Point N) (b : Bool) : Place s r N := (.inl b,o)
abbrev lonePlace (o : Point N) (l : Lone d s r) : Place s r N := (.inr (.inr l),o)

def innerBlock (h : Wide s r) (hu : 0 < U) (hw : 0 < w) (d : Bool) :=
  law (connected h hu hw d false) (connected h hu hw d true) (large d s r) (large d s r) (mirror h d) 1

def faceBlock (h : Wide s r) (hu : 0 < U) (hw : 0 < w) (ρ : Axis d → ℝ) (v : Reach d) :=
  phasedLaw (connected h hu hw d v.val.2.1) (connected h hu hw d v.val.2.2)
    (large d s r) (large d s r) (links h v.val.2.1 v.val.2.2 v.val.1) 1
    (Virtual.phase (-((side s r v.val.1:ℝ) * ρ v.val.1)))

def isolatedNet : Net Unit Empty := ⟨Empty.elim,Empty.elim,Empty.elim⟩
theorem isolated_ok (hu : 0 < U) : Connected isolatedNet U :=
  (Tile.isolated hu ()).positive

def atomBlock (hu : 0 < U) :=
  law (isolated_ok hu) (isolated_ok hu) Atom.sites Atom.sites 1 1

theorem as_channel (h : Wide s r) (hu : 0 < U) (hw : 0 < w)
    (hN : ∀ i, 3 ≤ N i) (ρ : Axis d → ℝ) (v : Channel s r N) :
    let D := building h hu hw N
    contribution h hu hw hN ρ v =
      D.paired (source v) (target v) (phasedLaw (D.piece (source v)).positive
        (D.piece (target v)).positive (D.piece (source v)).left (D.piece (target v)).left
        (table h hu hw hN v) 1
        (Virtual.phase (Tile.orientedPhase (side s r) ρ (target v).2 (source v).2))) := rfl

end Atlas

end Exciton
