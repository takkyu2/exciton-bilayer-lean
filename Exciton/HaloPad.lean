module

public import Exciton.HaloMean
public import Exciton.HaloField

/-! Turning a radial increment into the logarithm of a single analytic ratio. -/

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

variable {f g : (Point N → ℂ) → ℂ} {b₀ : ℝ}

def replaceAway (B : Finset (Point N)) (c : ℝ) (θ : Point N → ℂ) (o : Point N) :=
  if o ∈ B then θ o else (c:ℂ)

def quotientAt (f : (Point N → ℂ) → ℂ) (i : Point N) (B : Finset (Point N)) (c : ℝ)
    (θ : Point N → ℂ) :=
  f (replaceAway (insert i B) c θ)/f (replaceAway B c θ)

def rim (f : (Point N → ℂ) → ℂ) (i : Point N) (B : Finset (Point N)) (c : ℝ) :
    ℕ → (Point N → ℂ) → ℂ
  | 0 => quotientAt f i (nearBy distance i B 0) c
  | k+1 => fun θ => quotientAt f i (nearBy distance i B (k+1)) c θ /
        quotientAt f i (nearBy distance i B k) c θ

section
omit [∀ i, NeZero (N i)]

theorem replace_strip (ht : coverBand θ) (B : Finset (Point N)) (c : ℝ) :
    coverBand (replaceAway B c θ) := by
  intro o
  by_cases ho : o ∈ B
  · simpa [replaceAway,ho] using ht o
  simp [replaceAway,ho]

theorem LiveField.replace (hf : LiveField f) (B : Finset (Point N)) (c : ℝ) :
    LiveField (fun θ => f (replaceAway B c θ)) := by
  refine ⟨fun θ ht => hf.active _ (replace_strip ht B c),?_⟩
  intro X S hX hs
  apply hf.line (fun z => replaceAway B c (X z)) S _ (fun z hz => replace_strip (hs z hz) B c)
  intro i
  by_cases hi : i ∈ B
  · simpa only [replaceAway,ite_eq_left hi] using hX i
  simp only [replaceAway,ite_eq_right hi]
  fun_prop

theorem LiveField.quotient (hf : LiveField f) (i : Point N) (B : Finset (Point N)) (c : ℝ) :
    LiveField (quotientAt f i B c) :=
  (hf.replace _ c).div (hf.replace B c)

theorem LiveField.on_rim (hf : LiveField f) (i : Point N) (B : Finset (Point N)) (c : ℝ)
    (k : ℕ) : LiveField (rim f i B c k) := by
  cases k
  · exact hf.quotient ..
  exact (hf.quotient ..).div (hf.quotient ..)

theorem LiveField.value (hf : LiveField f) (i : Point N) (B : Finset (Point N)) (c : ℝ)
    (t : Point N → ℝ) : logged (quotientAt f i B c) t = restored (logged f) i B t c := by
  have hp (A : Finset (Point N)) : replaceAway A c (realLift t) = realLift (pool A t c) := by
    funext o
    by_cases ho : o ∈ A <;> simp [replaceAway,ho,realLift,pool]
  rw [show quotientAt f i B c = (fun θ => f (replaceAway (insert i B) c θ)/f (replaceAway B c θ)) from rfl,
    (hf.replace (insert i B) c).log_div (hf.replace B c),restored]
  simp only [logged,hp]

theorem LiveField.rim_value (hf : LiveField f) (i : Point N) (B : Finset (Point N)) (c : ℝ)
    (k : ℕ) (t : Point N → ℝ) :
    logged (rim f i B c k) t = annulus (logged f) distance i B k t c := by
  cases k with
  | zero => exact hf.value ..
  | succ k =>
    rw [rim,(hf.quotient ..).log_div (hf.quotient ..),hf.value,hf.value,annulus]

end
end Tide

end Atlas

end Exciton
