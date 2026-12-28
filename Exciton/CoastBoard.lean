module

public import Exciton.CoastReach
public import Exciton.ScreenProbe

/-! The tree, dimer and one-site island labels read only registers in their own cells. -/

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

def registerHome : BlockId s r N → Point N
  | .inl o => o
  | .inr (o,_) => o

def registers (s r : ℕ) [NeZero s] [NeZero r] (B : Finset (Point N)) :
    Finset (BlockId s r N) := univ.filter fun i => registerHome i ∈ B

def registerOf : Place s r N → BlockId s r N
  | (.inl _,o) => .inl o
  | (.inr (.inl _),o) => .inl o
  | (.inr (.inr l),o) => .inr (o,rackOf l)

@[simp] theorem register_mem {j : BlockId s r N} :
    j ∈ registers s r B ↔ registerHome j ∈ B := by simp [registers]

omit [NeZero s] [NeZero r] [∀ i, NeZero (N i)] in
@[simp] theorem read_here (p : Place s r N) : registerHome (registerOf p) = p.2 := by
  rcases p with ⟨b|e|l,o⟩ <;> rfl

theorem board_wired :
    (building h hu hw N).Wired (basis h hu hw N) registerOf := by
  rintro ⟨b|e|l,o⟩ u v he
  · exact congrArg (fun x => leg d s r (armCoord b x)) he
  · rfl
  exact congrArg (fun x => Atom.bitMap (Atom.mark (digit l) x)) he

theorem board_support (Q : Finset (Point N)) :
    ∀ p ∈ fullCells s r Q, registerOf p ∈ registers s r (touches h hu hw Q) := by
  intro p hp
  rw [register_mem,read_here]
  exact mem_union_left _ (on_board.mp hp)

def revise (δ : BayPair h hu hw N → ℝ) (u : ℝ) (I : Finset (BayPair h hu hw N))
    (Q : Finset (Point N)) (z z' : ℂ) :=
  (building h hu hw N).amendments (basis h hu hw N) (fullCells s r Q)
    (station h hu hw N) (routes h hu hw N) (assign h hu hw N) δ
    (phaseAt h hu hw N ρ) u I z z'

theorem revise_local (δ : BayPair h hu hw N → ℝ) (u : ℝ) (I : Finset (BayPair h hu hw N))
    (Q : Finset (Point N)) (z z' : ℂ) :
    Tied (building h hu hw N).label (fullCells s r Q) Register
      (registers s r (touches h hu hw Q)) (revise h hu hw ρ δ u I Q z z') := by
  apply (board_wired h hu hw).amendments (board_support h hu hw Q)
  intro p hp
  rw [register_mem,read_here]
  exact on_board.mp (touched_cover h hu hw Q hp)

end Atlas

end Exciton
