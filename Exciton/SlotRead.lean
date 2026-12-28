module

public import Exciton.SlotBase

/-! Site-by-site inverse to the register encoding. The degenerate-spin dimer has one admissible level. -/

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

theorem write_tree (σ : Board s r N) (o : Point N) (b : Bool) :
    writeBoard h hu hw σ (treePlace s r o b) =
      leg d s r (armCoord b (forestState σ o)) := rfl

theorem write_atom (σ : Board s r N) (o : Point N) (i : Rack d s r) (l : Bin i) :
    writeBoard h hu hw σ (lonePlace o l.val) =
      Atom.bitMap (Atom.mark l (trayState σ o i)) := by
  rcases l with ⟨l,rfl⟩
  rfl

theorem twin_unique (a b : Magnet.Band ({false} : Finset Bool)) : a=b := by
  have he : ({false} : Finset Bool)ᶜ.card = 1 := by decide
  have hx := band_hi a
  have hy := band_hi b
  have hl := band_lo a
  have hr := band_lo b
  exact Subtype.ext (le_antisymm (hx.trans ((card_singleton _).le.trans (he.ge.trans hr)))
    (hy.trans ((card_singleton _).le.trans (he.ge.trans hl))))

def readBoard (u : (building h hu hw N).Config) : Board s r N
  | .inl o => ((leg d s r).symm (u (treePlace s r o false)),
      (leg d s r).symm (u (treePlace s r o true)))
  | .inr (o,i) => univ.filter fun l : Bin i => Atom.bitMap.symm (u (lonePlace o l.val))

theorem read_write (σ : Board s r N) : readBoard h hu hw (writeBoard h hu hw σ) = σ := by
  funext a
  rcases a with o|⟨o,i⟩
  · change ((leg d s r).symm (writeBoard h hu hw σ (treePlace s r o false)),
      (leg d s r).symm (writeBoard h hu hw σ (treePlace s r o true))) = forestState σ o
    simp [write_tree,armCoord]
  change (univ.filter fun l : Bin i => Atom.bitMap.symm
    (writeBoard h hu hw σ (lonePlace o l.val))) = trayState σ o i
  ext l
  simp only [mem_filter,mem_univ,true_and,write_atom h hu hw σ o i l,Equiv.symm_apply_apply]
  simp [Atom.mark]

theorem write_read (u : (building h hu hw N).Config) : writeBoard h hu hw (readBoard h hu hw u) = u := by
  funext a
  rcases a with ⟨b|e|l,o⟩
  · change writeBoard h hu hw (readBoard h hu hw u) (treePlace s r o b) = u (treePlace s r o b)
    cases b <;> simp [write_tree,armCoord,forestState,readBoard]
  · exact twin_unique _ _
  change writeBoard h hu hw (readBoard h hu hw u) (lonePlace o l) = u (lonePlace o l)
  rw [show l=(digit l).val from rfl,write_atom]
  simp [trayState,readBoard,Atom.mark]

def basis (N : Axis d → ℕ) [∀ i, NeZero (N i)] :
    Board s r N ≃ (building h hu hw N).Config :=
  ⟨writeBoard h hu hw,readBoard h hu hw,read_write h hu hw,write_read h hu hw⟩

end Atlas

end Exciton
