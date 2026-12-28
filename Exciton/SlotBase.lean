module

public import Exciton.BayBlocks

/-! Local coordinates for coupled trees and the exact interacting singleton registers. -/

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

open Coupled
variable {i₃ : Rack d s r}

abbrev BlockId (s r : ℕ) (N : Axis d → ℕ) := Point N ⊕ Point N × Rack d s r

abbrev Register : BlockId s r N → Type
  | .inl _ => Coupled.Pair (Fan.count (Arm d) r)
  | .inr (_,i) => Finset (Bin i)

instance regFinite : ∀ j : BlockId s r N, Fintype (Register j)
  | .inl _ => inferInstanceAs (Fintype (Coupled.Pair (Fan.count (Arm d) r)))
  | .inr (_,i) => inferInstanceAs (Fintype (Finset (Bin i)))

instance regEq : ∀ j : BlockId s r N, DecidableEq (Register j)
  | .inl _ => inferInstanceAs (DecidableEq (Coupled.Pair (Fan.count (Arm d) r)))
  | .inr (_,i) => inferInstanceAs (DecidableEq (Finset (Bin i)))

instance regNonempty : ∀ j : BlockId s r N, Nonempty (Register j)
  | .inl _ => ⟨(0,0)⟩
  | .inr (_,_) => ⟨∅⟩

abbrev Board (s r : ℕ) (N : Axis d → ℕ) := (j : BlockId s r N) → Register j

def armPair (d : Bool) (s r : ℕ) :=
  labels (count_width (Arm d) s r)
def leg (d : Bool) (s r : ℕ) := numbers (count_width (Arm d) s r)

abbrev digit (l : Lone d s r) : Bin (rackOf l) := ⟨l,rfl⟩

def forestState (σ : Board s r N) (o : Point N) : Coupled.Pair (Fan.count (Arm d) r) :=
  σ (.inl o)
def trayState (σ : Board s r N) (o : Point N) (i : Rack d s r) : Finset (Bin i) :=
  σ (.inr (o,i))

abbrev AtLeg (d : Bool) (r : ℕ) := Coupled.At (Fan.count (Arm d) r)
def armCoord (b : Bool) (p : Coupled.Pair (Fan.count (Arm d) r)) := if b then p.2 else p.1

def writeOne (h : Wide s r) (hu : 0 < U) (hw : 0 < w) (σ : Board s r N)
    (o : Point N) : (a : Plot d s r) → (building h hu hw N).Spin (a,o)
  | .inl b => leg d s r (armCoord b (forestState σ o))
  | .inr (.inl _) => (⟨1,by decide⟩ : Magnet.Band ({false} : Finset Bool))
  | .inr (.inr l) => Atom.bitMap (Atom.mark (digit l) (trayState σ o (rackOf l)))

def writeBoard (h : Wide s r) (hu : 0 < U) (hw : 0 < w) (σ : Board s r N) :
    (building h hu hw N).Config := fun a => writeOne h hu hw σ a.2 a.1

end Atlas

end Exciton
