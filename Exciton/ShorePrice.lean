module

public import Exciton.ShoreFactor
public import Exciton.ShoreSupport
public import Exciton.ShoreGeometry
public import Exciton.PortPressure

/-! The microscopic mark estimate at fixed hopping, with all active registers displayed. -/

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

open Layout Thermal Ribbon Expansion
variable {δ : BayPair h hu hw N → ℝ} {z z' : ℂ} {β τ₀ a : ℝ}
  {S R : Finset (Place s r N)} {I : Finset (BayPair h hu hw N)}
  {M : Mat (Fock (Sites s r N))} {J : Mat (Fock (Sites s r N) × Board s r N)}

open Partitioned Clockwork Filter Topology
variable {Q Q' B B' : Finset (Point N)} {n₀ : ℕ} {l₀ : List (Event N)}
    {θ : Point N → ℂ} {C : Point N → Option Letter}
namespace Scene
variable {h : Wide s r} {hu : 0 < U} {hw : 0 < w}
variable (D : Scene h hu hw N)

def jumpScale (o : Point N) (e : Event N) := (6144:ℝ)^effort (hear o e)

omit [∀ i, NeZero (N i)] in
theorem register_one (i : BlockId s r N) : ‖(1:Mat (Register i))‖ = 1 := norm_one

set_option synthInstance.maxHeartbeats 160000 in
theorem jump_le (hN : ∀ i, 3 ≤ N i) {g : ℝ} (hz : Zone (Fan.count (Arm d) r) D.center g D.width)
    (B : Finset (Point N)) (e : Event N) :
    ‖Partitioned.slice (registers s r B) (D.jump e)‖ ≤ ∏ o ∈ B, jumpScale o e := by
  refine (slice_norm ..).trans ?_
  rw [register_prod]
  refine prod_le_prod₀ (fun _ _ => by positivity) fun o _ => ?_
  have hb : (∏ i : Rack d s r, ‖D.jump e (bankId o i)‖) = 1 := by
    refine prod_eq_one fun i _ => ?_
    rw [jump,shoot_clear]; exact register_one (bankId o i)
  rw [hb,mul_one,jump,shoot_local hN,jumpScale]
  cases hear o e with
  | none => rw [silent,effort,pow_zero]; exact (register_one (spineId s r o)).le
  | some l =>
    rw [silent,effort,pow_one]
    exact (hz.value_norm l).trans (by norm_num : (4:ℝ) ≤ 6144)

def coverPrice (x C : ℝ) :=
  let P := plan h hu hw d
  let k := maxIsland P.piece
  let b := incidenceBound (side s r (d:=d))
  patchCost b k (4*b) (thresholdOf P.piece) x C

def charge (x C : ℝ) (Q : Finset (Point N)) :=
  let B := touches h hu hw Q
  ‖volume Register (registers s r B)‖ *
    (coverPrice (d:=d) (h:=h) (hu:=hu) (hw:=hw) x C ^ (fullCells s r Q).card *
      (‖D.interior Q‖ * ‖Partitioned.slice (registers s r (B \ Q)) D.start‖ *
        Real.exp ‖onsite (registers s r B) D.driverAt‖))

def controlled (x C ε : ℝ) :=
  let P := plan h hu hw d
  let γ := thresholdOf P.piece
  let b := incidenceBound (side s r (d:=d))
  0 ≤ D.β ∧ 0 < ε ∧ D.β*D.v^2 ≤ x ∧ |D.v| ≤ allowedDew b γ (4*b) x ε ∧
    Real.exp (-(D.β*γ)) ≤ ε ∧ ‖D.bias‖+‖D.bias‖ ≤ C

end Scene

end Atlas

end Exciton
