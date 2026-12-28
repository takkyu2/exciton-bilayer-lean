module

public import Exciton.HaloRatio
public import Exciton.HelixTrace
public import Exciton.NettingPair

/-! The neutral correction to a single transverse insertion. -/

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
variable {d : Bool} {s r : ℕ} [NeZero s] [NeZero r] {i j : ℕ} {b : Bool}

variable {a a' : Arm d} {k k' : Fin (len s r)} {j₀ j₁ : Fin (2*r)}
  {t v : ℤ} {x y : Wood d s r}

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

open Layout Thermal Ribbon Expansion
variable {δ : BayPair h hu hw N → ℝ} {z z' : ℂ} {β τ₀ a : ℝ}
  {S R : Finset (Place s r N)} {I : Finset (BayPair h hu hw N)}
  {M : Mat (Fock (Sites s r N))} {J : Mat (Fock (Sites s r N) × Board s r N)}

open Partitioned Clockwork Filter Topology
variable {Q Q' B B' : Finset (Point N)} {n₀ : ℕ} {l₀ : List (Event N)}
    {θ : Point N → ℂ} {C : Point N → Option Letter}

namespace Tide
open Glide Reservoir
variable {h : Wide s r} {hu : 0 < U} {hw : 0 < w}
variable (P : Tide h hu hw N)
variable {K ε η γ : ℝ} {θ₀ : Point N → ℂ} {ψ z₀ : ℂ}

variable {φ : Point N → ℂ}

open Knots
variable {i : Point N} {k₀ : ℕ}

variable {j : Point N} {x y x' y' : ℂ}

variable {b₁ b₂ b₃ : Bool}

def solo (i : Point N) (b₁ b₂ : Bool) (o : Point N) : Option Letter :=
  if o = i then some (.hop b₁ b₂) else none

def message (θ : Point N → ℂ) (ψ z : ℂ) (C : Point N → Option Letter) :=
  P.curve hN θ C ψ z / P.curve hN θ (noneAt N) ψ z

theorem message_turn (θ : Point N → ℂ) (a : ℂ) (ψ z : ℂ) (hc : clear C) :
    P.message hN (fun o => θ o + a) ψ z C = P.message hN θ ψ z C := by
  rw [message,message,P.curve_turn hN _ _ hc,P.curve_turn hN _ _ none_clear]

theorem message_repeat (ht : parallel θ φ) (C : Point N → Option Letter) (ψ z : ℂ) :
    P.message hN θ ψ z C = P.message hN φ ψ z C := by
  rw [message,message,P.curve_repeat hN ht,P.curve_repeat hN ht]

section
omit [∀ i, NeZero (N i)]

theorem solo_clear (i : Point N) (b₁ b₂ : Bool) : clear (solo i b₁ b₂) := by
  intro o
  unfold solo
  split <;> simp

theorem solo_off (i : Point N) (b₁ b₂ : Bool) :
    ∀ o, o ≠ i → o ≠ i → solo i b₁ b₂ o = none := by
  intro o ho _
  simp [solo,ho]

def pureData (ht : coverBand θ) : Data N := ⟨θ,noneAt N,ht,none_clear⟩

def soloData (ht : coverBand θ) (i : Point N) (b₁ b₂ : Bool) : Data N :=
  ⟨θ,solo i b₁ b₂,ht,solo_clear i b₁ b₂⟩

def twinData (ht : coverBand θ) (i j : Point N) (b₁ b₂ : Bool) : Data N :=
  ⟨θ,twinLetter i j b₁ b₂,ht,twin_clear i j b₁ b₂⟩

end

omit [∀ (i : Axis d), NeZero (N i)] in
theorem solo_at (ht : coverBand θ) (i : Point N) (b₁ b₂ : Bool) :
    (pureData ht).localAt (soloData ht i b₁ b₂) i :=
  fun o ho => ⟨rfl,(solo_off i b₁ b₂ o ho ho).symm⟩

omit [∀ i, NeZero (N i)] in
theorem twin_at (ht : coverBand θ) (i j : Point N) (b₁ b₂ : Bool) :
    (soloData ht j b₂ false).localAt (twinData ht i j b₁ b₂) i :=
  fun o ho => ⟨rfl,by simp [soloData,solo,twinData,twinLetter,ho]⟩

end Tide

end Atlas

end Exciton
