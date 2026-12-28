module

public import Exciton.SlotLocal
public import Exciton.DeskPair

/-! The full sum over all singleton bonds reduces to the independent register generators. -/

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
variable {i₃ i₄ : Rack d s r} {σ τ : Board s r N}

variable (h : Wide s r) (hu : 0 < U) (hw : 0 < w)

open Desk
variable (hN : ∀ i, 3 ≤ N i) (ρ : Axis d → ℝ)

def bankOp (i : Rack d s r) :=
  Atom.total (isolated_ok hu) (isolated_ok hu) (beginAt i) (endAt i)

abbrev bankId (o : Point N) (i : Rack d s r) : BlockId s r N := .inr (o,i)

theorem tray_terms (o : Point N) :
    ∑ z : SmallEdge d s r, pull (basis h hu hw N)
      (contribution h hu hw hN ρ (.inr (.inr (o,z)))) =
    ∑ i : Rack d s r, insertAt Register (bankId o i) (bankOp hu i) := by
  rw [Fintype.sum_sigma]
  refine sum_congr rfl ?_
  intro i _
  rw [bankOp,Atom.total,insert_sum]
  exact sum_congr rfl fun e _ => insert_atom h hu hw hN ρ o i e

def onBoard : (i : BlockId s r N) → Mat (Register i)
  | .inl _ => mirrorOp h hu hw d
  | .inr (_,i) => bankOp hu i

theorem local_terms :
    sumLocal (onBoard (N:=N) h hu hw) =
    (∑ o : Point N, insertAt (Register (s:=s) (r:=r) (N:=N)) (.inl o) (mirrorOp h hu hw d)) +
    ∑ o : Point N, ∑ i : Rack d s r, insertAt Register (bankId o i) (bankOp hu i) := by
  rw [sumLocal,Fintype.sum_sum_type,Fintype.sum_prod_type]
  rfl

end Atlas

end Exciton
