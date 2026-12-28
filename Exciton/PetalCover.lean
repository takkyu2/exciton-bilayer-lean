module

public import Exciton.PetalCells

/-! Connected supports, their linear size, and counting locally available marks. -/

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

open Census Fragments
variable {P P' : Finset (BayPair h hu hw N ⊕ Place s r N)}

open scoped Classical

theorem left_join (P P' : Finset (BayPair h hu hw N ⊕ Place s r N)) :
    (P ∪ P').toLeft = P.toLeft ∪ P'.toLeft := by ext; simp

theorem right_join (P P' : Finset (BayPair h hu hw N ⊕ Place s r N)) :
    (P ∪ P').toRight = P.toRight ∪ P'.toRight := by ext; simp

theorem occupied_cover :
    Cover adjacent (occupied h hu hw (N:=N)) := by
  constructor
  · have hi : Layout.incident (station h hu hw N) ∅ = ∅ := by ext; simp [in_incident]
    have he : (∅ : Finset (BayPair h hu hw N ⊕ Place s r N)).toLeft = ∅ := by ext; simp
    have hf : (∅ : Finset (BayPair h hu hw N ⊕ Place s r N)).toRight = ∅ := by ext; simp
    simp [occupied,he,hf,touches,markedCells,fullCells,hi,cellsOf,footprint]
  · intro P Q
    rw [occupied,left_join,right_join,marks_union,touches_union]
    rfl
  · intro k
    obtain ⟨x,hx,_⟩ := one_center h hu hw k
    exact ⟨x,in_touches h hu hw _ hx⟩
  intro B B' _ hs k ht
  obtain ⟨x,hx,he⟩ := one_center h hu hw k
  have hh (y) (hy : y ∈ occupied h hu hw {k}) : x ∈ B ↔ y ∈ B := by
    obtain ⟨z,hz,hzy⟩ := touches_step h hu hw hy
    have hzx := ht (in_touches h hu hw _ hz)
    exact (same_part hs (ht (in_touches h hu hw _ hx)) hzx (he z hz)).trans
      (same_part hs hzx (ht hy) hzy)
  by_cases hb : x ∈ B
  · exact Or.inl fun y hy => (hh y hy).mp hb
  exact Or.inr fun y hy => (mem_union.mp (ht hy)).resolve_left (mt (hh y hy).mpr hb)

def markCount (d : Bool) (s r : ℕ) [NeZero s] [NeZero r] :=
  (Torus.incidenceBound (side s r (d:=d)) + 1) * Fintype.card (Plot d s r)

theorem occupied_count (B : Finset (Point N)) :
    (allowed (occupied h hu hw) B).card ≤ markCount d s r * B.card := by
  let P := allowed (occupied h hu hw) B
  have hs : occupied h hu hw P ⊆ B :=
    (occupied_cover h hu hw).fits.mp (Subset.refl P)
  have hm : fullCells s r (markedCells h hu hw P.toLeft P.toRight) ⊆ fullCells s r B :=
    fun _ hx => on_board.mpr (hs (in_touches h hu hw _ (on_board.mp hx)))
  obtain ⟨hi,hr⟩ := marks_cover h hu hw P.toLeft P.toRight
  have hk := card_le_card (enclosed_incident (hi.trans hm))
  have hh := incident_count (Tile.direct_cap (plan h hu hw d) N) (fullCells s r B)
  have ht := Nat.add_le_add (hk.trans hh) (card_le_card (hr.trans hm))
  rw [card_toLeft_add_card_toRight,full_size] at ht
  exact ht.trans (le_of_eq (by unfold markCount; ring))

theorem occupied_size (P : Finset (BayPair h hu hw N ⊕ Place s r N)) :
    (occupied h hu hw P).card ≤ (2*touchFactor d s r)*P.card := by
  refine (marks_budget h hu hw P.toLeft P.toRight).trans ?_
  rw [mul_comm 2 (touchFactor d s r),mul_assoc]
  exact Nat.mul_le_mul_left _ (by rw [← P.card_toLeft_add_card_toRight]; omega)

end Atlas

end Exciton
