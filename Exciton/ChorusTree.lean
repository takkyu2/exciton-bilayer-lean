module

public import Exciton.ChorusJoin
public import Exciton.ChorusLeg

/-! Bare transverse letters in a cell have the same entire low columns as the register letters. -/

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

def bare (o : Point N) (b e : Bool) :=
  (building h hu hw N).singing (treePlace s r o (!b)) e

theorem bare_based (o : Point N) (b e : Bool) :
    Based (building h hu hw N).label (fullCells s r {o}) (bare h hu hw o b e) :=
  (building h hu hw N).singing_based (a:=treePlace s r o (!b))
    (on_board.mpr (mem_singleton_self o)) e

theorem bare_norm (o : Point N) (b e : Bool) :
    ‖bare h hu hw o b e‖ ≤ maxIsland (plan h hu hw d).piece :=
  ((building h hu hw N).singing_norm (treePlace s r o (!b)) e).trans
    (Nat.cast_le.mpr (repeat_size (plan h hu hw d).piece Prod.fst (Tile.copies _ N) _))

theorem bare_low (o : Point N) (b e : Bool) (u v : (building h hu hw N).Config) :
    treeEmbed h hu hw o (ladder (Fan.count (Arm d) r) b e) *
        (building h hu hw N).spinUnit u v =
    bare h hu hw o b e * (building h hu hw N).spinUnit u v := by
  let D := building h hu hw N
  let j := treePlace s r o false
  let k := treePlace s r o true
  change D.joinOp j k ((ladder (Fan.count (Arm d) r) b e).submatrix
    (labels (count_width (Arm d) s r)).symm (labels (count_width (Arm d) s r)).symm) * _ = _
  cases b
  · rw [song_right]
    exact D.singing_right (a:=j) (c:=k) (by simp [j,k,treePlace]) e u v
  rw [song_left]
  exact D.singing_left j k e u v

theorem bare_action (o : Point N) (κ : ℝ) (b e : Bool) :
    (building h hu hw N).MovesAs (κ • bare h hu hw o b e)
      ((Desk.pull (basis h hu hw N)).symm
        (insertAt Register (spineId s r o) ((Letter.hop b e).value (Fan.count (Arm d) r) κ))) := by
  intro u v
  rw [Matrix.smul_mul,← bare_low,← Matrix.smul_mul,← Complex.coe_smul,← map_smul,
    Complex.coe_smul]
  exact tree_action h hu hw o _ u v

end Atlas

end Exciton
