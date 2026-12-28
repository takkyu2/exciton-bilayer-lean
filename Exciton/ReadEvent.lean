module

public import Exciton.SlotMesh
public import Exciton.BeatProduct

/-! At a fixed tree register a physical event contributes one letter or no letter. -/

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

variable {a₄ F : ℝ} {ζ : ℂ}

open scoped Kronecker ComplexConjugate ComplexOrder
variable {κ : ℝ}

open Clockwork
variable {n' m' : ℕ} {l₀ : List (Event N)} {θ : BlockId s r N → ℂ}

instance reachPossible (d : Bool) : Nonempty (Reach d) :=
  ⟨(xDir d,false,false),by simp [xDir,acrossFace]⟩

def origin (e : Event N) := e.1
def arrival (e : Event N) := tip (e.1,e.2.1.val.1)

def hear (o : Point N) (e : Event N) :=
  if o=origin e then some (firstLetter e.2.1.val.2.1 e.2.2) else
  if o=arrival e then some (lastLetter e.2.1.val.2.2 e.2.2) else none

include hN in
omit [∀ (i : Axis d), NeZero (N i)] in
theorem no_return (e : Event N) : arrival e ≠ origin e := moved hN _ _

include hN in
omit [∀ (i : Axis d), NeZero (N i)] in
theorem shoot_local (s r : ℕ) [NeZero s] [NeZero r] (κ : ℝ) (o : Point N) (e : Event N) :
    shoot s r κ e (spineId s r o) = silent (Fan.count (Arm d) r) κ (hear o e) := by
  change play s r κ (origin e) _ (spineId s r o) *
    play s r κ (arrival e) _ (spineId s r o) = _
  by_cases ho : o=origin e
  · subst o
    simp [hear,silent,play,localize,spineId,(no_return hN e).symm]
  by_cases he : o=arrival e
  · subst o; simp [hear,silent,play,localize,spineId,ho]
  simp [hear,silent,play,localize,spineId,ho,he]

omit [∀ (i : Axis d), NeZero (N i)] in
theorem shoot_clear (κ : ℝ) (o : Point N) (i : Rack d s r) (e : Event N) :
    shoot s r κ e (bankId o i) = 1 := by
  simp [shoot,play,localize,spineId,bankId]

def observe (s r : ℕ) (κ : ℝ) (S : Point N → Option Letter) :
    (j : BlockId s r N) → Mat (Register j)
  | .inl o => silent (Fan.count (Arm d) r) κ (S o)
  | .inr _ => 1

end Atlas

end Exciton
