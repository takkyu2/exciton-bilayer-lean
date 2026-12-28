module

public import Exciton.ReadResum
public import Exciton.KnotSafe

/-! Clock incidence yields a dependence relation of degree at most six, independent of the time mesh. -/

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

def adjacent (o : Point N) :=
  univ.image (fun i : Axis d => tip (o,i)) ∪ univ.image (fun i : Axis d => o - Torus.unit N i)

omit [∀ (i : Axis d), NeZero (N i)] in
theorem adjacent_card (o : Point N) : (adjacent o).card ≤ 6 := by
  apply (card_union_le ..).trans
  have hd : (univ : Finset (Axis d)).card ≤ 3 := by rw [card_univ]; exact dim_le d
  exact Nat.add_le_add (card_image_le.trans hd) (card_image_le.trans hd)

omit [∀ (i : Axis d), NeZero (N i)] in
theorem ear_pair (e : Event N) :
    arrival e ∈ adjacent (origin e) ∧ origin e ∈ adjacent (arrival e) := by
  refine ⟨mem_union_left _ (mem_image.mpr ⟨e.2.1.val.1,mem_univ _,rfl⟩),
    mem_union_right _ (mem_image.mpr ⟨e.2.1.val.1,mem_univ _,?_⟩)⟩
  simp [origin,arrival,tip]

theorem clear_ears (hd : Disjoint A L) (hs : Disjoint (nearby adjacent A) L) (n : ℕ) :
    Disjoint (nearby (ear n) A) (nearby (ear n) L) := by
  rw [disjoint_left]
  intro p hp hq
  obtain ⟨x,hx,he⟩ := mem_biUnion.mp hp
  obtain ⟨y,hy,hf⟩ := mem_biUnion.mp hq
  rcases (hears_iff ..).mp he with rfl|rfl <;>
    rcases (hears_iff ..).mp hf with rfl|rfl
  · exact disjoint_left.mp hd hx hy
  · exact disjoint_left.mp hs (covers hx (ear_pair p.2).1) hy
  · exact disjoint_left.mp hs (covers hx (ear_pair p.2).2) hy
  exact disjoint_left.mp hd hx hy

end Atlas

end Exciton
