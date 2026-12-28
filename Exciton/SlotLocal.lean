module

public import Exciton.SlotLone
public import Exciton.DeskSector
public import Exciton.DeskHeat

/-! The untwisted intracell terms after the canonical change of basis. -/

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

def mirrorOp (d : Bool) :=
  (innerBlock h hu hw d).submatrix (armPair d s r) (armPair d s r)

theorem insert_mirror (o : Point N) :
    pull (basis h hu hw N) (contribution h hu hw hN ρ (.inl o)) =
      insertAt (Register (s:=s) (r:=r) (N:=N)) (.inl o) (mirrorOp h hu hw d) := by
  classical
  have hne : treePlace s r o false ≠ treePlace s r o true := by simp [treePlace]
  ext σ τ
  rw [as_inner,pull_apply,Layout.pair_eval _ hne,insert_apply]
  exact if_congr (inner_fixed h hu hw σ τ o) rfl rfl

theorem insert_atom (o : Point N) (i : Rack d s r) (e : Short i) :
    pull (basis h hu hw N) (contribution h hu hw hN ρ (.inr (.inr (o,⟨i,e⟩)))) =
      insertAt (Register (s:=s) (r:=r) (N:=N)) (.inr (o,i))
        (Atom.operator (isolated_ok hu) (isolated_ok hu) (beginAt i e) (endAt i e)) := by
  classical
  let p := beginAt i e
  let q := endAt i e
  have hne : lonePlace o p.val ≠ lonePlace o q.val :=
    fun he => local_distinct h i e (Subtype.ext (Sum.inr.inj (Sum.inr.inj (congrArg Prod.fst he))))
  ext σ τ
  rw [as_atom,pull_apply,Layout.pair_eval _ hne,insert_apply]
  have hb (σ : Board s r N) (l : Bin i) : basis h hu hw N σ (lonePlace o l.val) =
      Atom.asBit (Atom.mark l (trayState σ o i)) := write_atom h hu hw σ o i l
  change (if ExceptTwo (lonePlace o p.val) (lonePlace o q.val)
      (basis h hu hw N σ) (basis h hu hw N τ) then atomBlock hu
        (basis h hu hw N σ (lonePlace o p.val),basis h hu hw N σ (lonePlace o q.val))
        (basis h hu hw N τ (lonePlace o p.val),basis h hu hw N τ (lonePlace o q.val)) else 0) =
    (if Except (.inr (o,i)) σ τ then Atom.operator (isolated_ok hu) (isolated_ok hu)
        p q (trayState σ o i) (trayState τ o i) else 0)
  simp only [atom_fixed h hu hw σ τ o i p q,hb,Atom.operator,Matrix.of_apply,Atom.readPair,
    atomBlock,ite_and]

end Atlas

end Exciton
