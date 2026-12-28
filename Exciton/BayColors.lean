module

public import Exciton.BayTables
public import Exciton.PortTerms
public import Exciton.PortPhase
public import Exciton.CellChecker

/-! The sign of every mobile matrix is fixed by its support. The dimer indicators agree with zero width. -/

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

theorem active_aligned (h : Wide s r) (hu : 0 < U) (hw : 0 < w) (hN : ∀ i, 3 ≤ N i)
    (v : Channel s r N) :
    (building h hu hw N).colorAt (routes h hu hw N) (assign h hu hw N) (parcel h hu hw hN v)
      (source v) (target v) 1 := by
  change Aligned ((building h hu hw N).piece (source v)).left
    ((building h hu hw N).piece (target v)).left (table h hu hw hN v) 1
  rcases v with o|⟨o,v⟩|⟨o,z⟩
  · rw [mirror_table]
    exact aligned_inner h d
  · rw [outer_table]
    exact aligned_outer h _ _ _
  rw [atom_table]
  change Aligned (univ : Finset Unit) (univ : Finset Unit) (1 : Mat Unit) 1
  exact ⟨by intro x y; cases x; cases y; simp,by simp [Magnet.color],one_mul _⟩

theorem table_nonzero (h : Wide s r) (hu : 0 < U) (hw : 0 < w) (hN : ∀ i, 3 ≤ N i)
    (v : Channel s r N) : table h hu hw hN v ≠ 0 := by
  obtain ⟨x,y,i,hi⟩ := reaches h hu hw v
  intro he
  have hh := congrFun (congrFun he x) y
  rw [table_entry,ite_eq_left ⟨i,hi⟩,Matrix.zero_apply] at hh
  exact one_ne_zero hh

theorem is_mobile (h : Wide s r) (hu : 0 < U) (hw : 0 < w) (a : Place s r N)
    (ha : (building h hu hw N).largeAt a) : mobile a.1 := by
  rcases a with ⟨b|e|l,o⟩
  · trivial
  · change ({false} : Finset Bool)ᶜ.card < ({false} : Finset Bool).card at ha
    exact (show ¬ ({false} : Finset Bool)ᶜ.card < ({false} : Finset Bool).card by decide) ha
  trivial

end Atlas

end Exciton
