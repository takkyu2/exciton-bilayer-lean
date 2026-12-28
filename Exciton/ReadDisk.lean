module

public import Exciton.ReadAll
public import Exciton.ReservoirInner
public import Exciton.DeskComplexTag

/-! Dimensionless complex charge coordinate and the two factors of a single-cell transform. -/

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

variable (D : ∀ i : BlockId s r N, Mat (Register i)) (κ : ℝ) (B : Point N → Option Letter)
  (t₀ : ℂ) (θ : BlockId s r N → ℂ) (l₀ : List (Event N)) (S : Finset (Beats (Event N) n'))
variable {v₂ g ε : ℝ}
open Census
open Filter Topology
variable {a : ℝ}
open Knots
variable {A L : Finset (Point N)} {η : ℝ}
open Reservoir
variable {t₁ C₁ : ℝ}
variable {ω b₀ b₁ δ y : ℝ}
variable {z : ℂ} {K : ℝ}

def spanR (d : Bool) (s r : ℕ) [NeZero s] [NeZero r] (a F : ℝ) :=
  Reservoir.width (bankLaw d s r a) (a*F)

def readShift (d : Bool) (s r : ℕ) [NeZero s] [NeZero r] (a F : ℝ) (z : ℂ) :=
  z / (spanR d s r a F:ℂ)

def readTime (d : Bool) (s r : ℕ) [NeZero s] [NeZero r] (a F : ℝ) (z : ℂ) :=
  -(readShift d s r a F z)*Complex.I

def baselineMean (d : Bool) (s r : ℕ) [NeZero s] [NeZero r] (a F : ℝ) :=
  (spineLaw hu hw d s r a).mean (a*F)

def treeOnly (d : Bool) (s r : ℕ) [NeZero s] [NeZero r] (a F : ℝ) (z : ℂ) :=
  (spineLaw hu hw d s r a).centeredExp (a*F) (readShift d s r a F z)

def bankOnly (d : Bool) (s r : ℕ) [NeZero s] [NeZero r] (a F : ℝ) (z : ℂ) :=
  bankPart (bankLaw d s r a) (a*F) z

def siteSignal (d : Bool) (s r : ℕ) [NeZero s] [NeZero r] (a F : ℝ) (z : ℂ) :=
  normalized (spineLaw hu hw d s r a) (bankLaw d s r a) (a*F) z

theorem to_source (d : Bool) (s r : ℕ) [NeZero s] [NeZero r] (a F : ℝ) (z : ℂ) :
    readTime d s r a F z * Complex.I = readShift d s r a F z := by
  rw [readTime,mul_assoc,Complex.I_mul_I,neg_mul_neg, mul_one]

theorem on_scale (d : Bool) (s r : ℕ) [NeZero s] [NeZero r] (a F : ℝ) (z : ℂ) :
    scalarPart hu hw d s r a F (readTime d s r a F z) = siteSignal hu hw d s r a F z := by
  rw [scalarPart,to_source]
  rfl

theorem signal_product (d : Bool) (s r : ℕ) [NeZero s] [NeZero r] (a F : ℝ) (z : ℂ) :
    siteSignal hu hw d s r a F z =
      treeOnly hu hw d s r a F z * bankOnly d s r a F z := rfl

def baseAmp (a F : ℝ) (z : ℂ) (o : Point N) :=
  (exp (drivenHeat h hu hw a F (spineId s r o))).trace *
    Complex.exp (readShift d s r a F z * baselineMean hu hw d s r a F)

omit [∀ (i : Axis d), NeZero (N i)] in
theorem base_ne (ha : 0 < a) (F : ℝ) (z : ℂ) (o : Point N) :
    baseAmp h hu hw a F z o ≠ 0 :=
  mul_ne_zero (spine_data h hu hw ha F o).active (Complex.exp_ne_zero _)

omit [∀ (i : Axis d), NeZero (N i)] in
theorem tree_equal (ha : 0 < a) (F : ℝ) (z : ℂ) (o : Point N) :
    bareRead (drivenHeat h hu hw a F) (readTime d s r a F z) (spineId s r o) =
      baseAmp h hu hw a F z o * treeOnly hu hw d s r a F z := by
  rw [reading_eq,to_source,(spine_data h hu hw ha F o).factor]
  rfl

end Atlas

end Exciton
