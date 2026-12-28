module

public import Exciton.HaloPad
public import Exciton.HaloPeriod

/-! Exponential control of a radial layer in the complex strip. -/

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

def atlasField (C : Point N → Option Letter) (ψ z : ℂ) (θ : Point N → ℂ) :=
  P.curve hN θ C ψ z

def haloCost (γ : ℝ) (k : ℕ) := 640 * γ * (1/16:ℝ)^k

namespace Data
variable (A : Data N)
omit [∀ i, NeZero (N i)]

def limited (B : Finset (Point N)) (c : ℝ) : Data N :=
  ⟨replaceAway B c A.angle,A.letter,replace_strip A.strip B c,A.fine⟩

theorem one (i : Point N) (B : Finset (Point N)) (c : ℝ) :
    (A.limited B c).localAt (A.limited (insert i B) c) i := by
  intro o ho
  exact ⟨by simp [limited,replaceAway,ho],rfl⟩

theorem inside (i : Point N) (B : Finset (Point N)) (k : ℕ) (c : ℝ) :
    (A.limited (nearBy distance i B (k+1)) c).sameOn
      (A.limited (nearBy distance i B k) c) i k := by
  intro o ho
  have hh : distance i o ≤ k+1+1 := ho.trans (Nat.le_succ _)
  exact ⟨by simp [limited,replaceAway,nearBy,ho,hh],rfl⟩

theorem inside_insert (i : Point N) (B : Finset (Point N)) (k : ℕ) (c : ℝ) :
    (A.limited (insert i (nearBy distance i B (k+1))) c).sameOn
      (A.limited (insert i (nearBy distance i B k)) c) i k := by
  intro o ho
  have hh : distance i o ≤ k+1+1 := ho.trans (Nat.le_succ _)
  exact ⟨by simp [limited,replaceAway,nearBy,ho,hh],rfl⟩

end Data

namespace Settings
variable {P : Tide h hu hw N} (q : P.Settings K ε η γ)
include q
include hN


theorem living (hc : clear C) (hp : phaseRoom ψ) (hz : ‖z₀‖ ≤ 2) :
    LiveField (P.atlasField hN C ψ z₀) :=
  ⟨fun _ ht => q.curve_ne hN ht hc hp hz,
   fun X _ hf hs => q.analytic_line hN (f:=X) hf hs hc hp hz⟩

theorem rim_bound (hc : clear C) (hp : phaseRoom ψ) (hz : ‖z₀‖ ≤ 2)
    (i : Point N) (B : Finset (Point N)) (c : ℝ) (k : ℕ)
    (θ : Point N → ℂ) (ht : coverBand θ) :
    ‖rim (P.atlasField hN C ψ z₀) i B c k θ - 1‖ ≤ haloCost γ k := by
  let A : Data N := ⟨θ,C,ht,hc⟩
  cases k with
  | zero =>
    exact (q.at_one hN (A.one i (nearBy distance i B 0) c) hp hz).trans
      (by simp only [haloCost,pow_zero,mul_one]; linarith [q.pos])
  | succ k =>
    exact (q.buffered hN (A.one i (nearBy distance i B (k+1)) c)
      (A.one i (nearBy distance i B k) c) (A.inside i B k c)
      (A.inside_insert i B k c) hp hz).trans_eq (by rw [fade,haloCost,pow_succ]; ring)

end Settings
end Tide

end Atlas

end Exciton
