module

public import Exciton.ExteriorBoard
public import Exciton.PortTwist

/-! Whole periodic cells covering the marks and the cells touched by the boundary correction. -/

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

variable {Q Q' : Finset (Point N)} {b₀ : ℕ}

def fullCells (s r : ℕ) [NeZero s] [NeZero r] (Q : Finset (Point N)) : Finset (Place s r N) := univ ×ˢ Q

def cellsOf (S : Finset (Place s r N)) := S.image Prod.snd

def markedCells (I : Finset (BayPair h hu hw N)) (R : Finset (Place s r N)) :=
  cellsOf (footprint (station h hu hw N) I ∪ R)

def touches (Q : Finset (Point N)) := Q ∪
  cellsOf (footprint (station h hu hw N) (incident (station h hu hw N) (fullCells s r Q)))

omit [∀ (i : Axis d), NeZero (N i)] in
@[simp] theorem on_board {p : Place s r N} : p ∈ fullCells s r Q ↔ p.2 ∈ Q := by
  simp [fullCells]

omit [∀ (i : Axis d), NeZero (N i)] in
theorem cells_cover (S : Finset (Place s r N)) : S ⊆ fullCells s r (cellsOf S) :=
  fun _ h => on_board.mpr (mem_image_of_mem _ h)

theorem marks_cover (I : Finset (BayPair h hu hw N)) (R : Finset (Place s r N)) :
    footprint (station h hu hw N) I ⊆ fullCells s r (markedCells h hu hw I R) ∧
    R ⊆ fullCells s r (markedCells h hu hw I R) :=
  union_subset_iff.mp (cells_cover _)

theorem touched_cover (Q : Finset (Point N)) :
    footprint (station h hu hw N) (incident (station h hu hw N) (fullCells s r Q)) ⊆
      fullCells s r (touches h hu hw Q) :=
  fun _ h => on_board.mpr (mem_union_right _ (mem_image_of_mem _ h))

omit [NeZero s] [NeZero r] [∀ (i : Axis d), NeZero (N i)] in
theorem size_of_cells (S : Finset (Place s r N)) : (cellsOf S).card ≤ S.card := card_image_le

omit [∀ (i : Axis d), NeZero (N i)] in
theorem full_size (Q : Finset (Point N)) :
    (fullCells s r Q).card = Fintype.card (Plot d s r)*Q.card := by
  rw [fullCells,card_product,card_univ]

theorem ends_size (I : Finset (BayPair h hu hw N)) :
    (footprint (station h hu hw N) I).card ≤ 2*I.card := by
  let G := station h hu hw N
  have he (i) : (G.ends i).card = 2 := by simp [Links.ends,G.proper]
  refine (card_biUnion_le ..).trans ?_
  change ∑ i ∈ I, (G.ends i).card ≤ 2*I.card
  simp only [he,sum_const,smul_eq_mul]
  omega

theorem marks_size (I : Finset (BayPair h hu hw N)) (R : Finset (Place s r N)) :
    (markedCells h hu hw I R).card ≤ 2*I.card + R.card :=
  (size_of_cells _).trans ((card_union_le ..).trans
    (Nat.add_le_add_right (ends_size h hu hw I) _))

theorem touch_size (hd : (station h hu hw N).Degree b₀) (Q : Finset (Point N)) :
    (touches h hu hw Q).card ≤ (1 + 2*Fintype.card (Plot d s r)*b₀)*Q.card := by
  unfold touches
  refine (card_union_le _ _).trans ?_
  have ha := incident_count hd (fullCells s r Q)
  rw [full_size] at ha
  refine (Nat.add_le_add_left ((size_of_cells _).trans ((ends_size h hu hw _).trans
    (Nat.mul_le_mul_left 2 ha))) _).trans ?_
  exact le_of_eq (by ring)

def touchFactor (d : Bool) (s r : ℕ) [NeZero s] [NeZero r] :=
  1 + 2*Fintype.card (Plot d s r)*Torus.incidenceBound (side s r (d:=d))

theorem marks_budget (I : Finset (BayPair h hu hw N)) (R : Finset (Place s r N)) :
    (touches h hu hw (markedCells h hu hw I R)).card ≤ touchFactor d s r*(2*I.card+R.card) :=
  (touch_size h hu hw (Tile.direct_cap (plan h hu hw d) N) _).trans
    (Nat.mul_le_mul_left _ (marks_size h hu hw I R))

end Atlas

end Exciton
