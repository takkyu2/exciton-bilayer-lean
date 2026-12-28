module

public import Exciton.SlotEnds
public import Exciton.DeskPair
public import Exciton.DeskSector
public import Exciton.CoupledArms

/-! A physical face term becomes an operator on two registers, with no density or factorization assumption. -/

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

def crossBlock (v : Reach d) := between (Fan.count (Arm d) r) v.val.2.1 v.val.2.2
  ((faceBlock h hu hw ρ v).submatrix (armPair d s r) (armPair d s r))

theorem insert_face (o : Point N) (v : Reach d) :
    pull (basis h hu hw N) (contribution h hu hw hN ρ (.inr (.inl (o,v)))) =
    joint (Register (s:=s) (r:=r) (N:=N)) (.inl o) (.inl (tip (o,v.val.1))) (crossBlock h hu hw ρ v) := by
  classical
  have ho := (moved hN o v.val.1).symm
  have hne : treePlace s r o v.val.2.1 ≠ treePlace s r (tip (o,v.val.1)) v.val.2.2 :=
    fun he => ho (congrArg Prod.snd he)
  ext σ τ
  rw [as_face,pull_apply,Layout.pair_eval _ hne,joint_apply,crossBlock,between_apply]
  rw [← ite_and]
  exact if_congr (face_fixed h hu hw σ τ ho _ _) rfl rfl

end Atlas

end Exciton
