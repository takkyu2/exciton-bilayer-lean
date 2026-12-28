module

public import Mathlib

/-!
Two layers of spinless electrons. The occupation strings start from an empty
first layer and a filled second layer. A true bit labels the second layer.
Every site in the second string therefore denotes a hole. The two factors
are ordered consecutively. No on-site states are removed.
-/

@[expose] public section
noncomputable section
open Finset Matrix
open scoped ComplexConjugate Kronecker
namespace Exciton

abbrev Mat (ι : Type) := Matrix ι ι ℂ
abbrev Fock (X : Type) := Finset X × Finset X
abbrev Fixed (X : Type) (m : ℕ) := {s : Finset X // s.card = m}
abbrev Sector (X : Type) (m : ℕ) := Fixed X m × Fixed X m

/-- An edge has one specified orientation. Its reverse is included by adjunction. -/
structure Net (X E : Type) where
  dst : E → X
  src : E → X
  amp : E → ℝ

variable {X E : Type} [Fintype X] [DecidableEq X]

def flipAt (x : X) (s : Finset X) := if x ∈ s then s.erase x else insert x s
def jw (x : X) (s : Finset X) : ℂ :=
  (-1) ^ (s.filter fun y => Fintype.equivFin X y < Fintype.equivFin X x).card

/-- In a single factor, true creates an excitation relative to the reference. -/
def bit (x : X) (p : Bool) : Mat (Finset X) := Matrix.of fun s r =>
  if decide (x ∈ s) = p ∧ r = flipAt x s then jw x s else 0

def parity (X : Type) [Fintype X] [DecidableEq X] : Mat (Finset X) :=
  diagonal fun s => (-1) ^ s.card

def create (x : X) (b : Bool) : Mat (Fock X) :=
  if b then parity X ⊗ₖ bit x false else bit x true ⊗ₖ 1
def destroy (x : X) (b : Bool) := (create x b)ᴴ
def hop (x y : X) (b : Bool) := create x b * destroy y b
def exciton (x : X) := create x false * destroy x true

def embed (m : ℕ) (s : Sector X m) : Fock X := (s.1.val, s.2.val)
def block (m : ℕ) (A : Mat (Fock X)) := A.submatrix (embed m) (embed m)

def weight (t a : ℝ) : ℂ := t * Complex.exp (a * Complex.I)

variable [Fintype E]

def forward (g : Net X E) (A : E → ℝ) (b : Bool) : Mat (Fock X) :=
  ∑ e, weight (g.amp e) (A e) • hop (g.dst e) (g.src e) b

def full (g : Net X E) (U : ℝ) (A B : E → ℝ) : Mat (Fock X) :=
  -(forward g A false + (forward g A false)ᴴ) +
    (forward g B true + (forward g B true)ᴴ) +
    U • (∑ x : X, hop x x false * hop x x true)

def H (g : Net X E) (m : ℕ) (U : ℝ) (A B : E → ℝ) :=
  block m (full g U A B)
def heat (g : Net X E) (m : ℕ) (U β : ℝ) (A B : E → ℝ) :=
  NormedSpace.exp ((-β) • H g m U A B)
def Z (g : Net X E) (m : ℕ) (U β : ℝ) (A B : E → ℝ) : ℝ :=
  (heat g m U β A B).trace.re
def G (g : Net X E) (m : ℕ) (U β : ℝ) (A : E → ℝ) (x y : X) : ℂ :=
  (heat g m U β A A * block m (exciton x * (exciton y)ᴴ)).trace /
    (Z g m U β A A : ℂ)

def free (g : Net X E) (m : ℕ) (U β : ℝ) (A B : E → ℝ) : ℝ :=
  -Real.log (Z g m U β A B) / β

/-- The unnormalised finite-volume curvature along a line of seam angles. -/
def curvature (g : Net X E) (m : ℕ) (U β : ℝ) (A B : E → ℝ) : ℝ :=
  deriv (deriv fun s : ℝ => free g m U β (s • A) (s • B)) 0

end Exciton
