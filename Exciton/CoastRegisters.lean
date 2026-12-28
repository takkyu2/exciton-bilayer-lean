module

public import Exciton.CoastBoard

/-! Bookkeeping for all tree and reservoir registers in an arbitrary cell set. -/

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

theorem register_union (B B' : Finset (Point N)) :
    registers s r (B ∪ B') = registers s r B ∪ registers s r B' := by ext; simp

theorem register_compl (B : Finset (Point N)) :
    registers s r Bᶜ = (registers s r B)ᶜ := by ext; simp

theorem register_diff (B B' : Finset (Point N)) :
    registers s r (B \ B') = registers s r B \ registers s r B' := by ext; simp

theorem register_apart (hd : Disjoint B B') : Disjoint (registers s r B) (registers s r B') :=
  disjoint_left.mpr fun _ h k => disjoint_left.mp hd (register_mem.mp h) (register_mem.mp k)

theorem register_mono (hb : B ⊆ B') : registers s r B ⊆ registers s r B' :=
  fun _ h => register_mem.mpr (hb (register_mem.mp h))

theorem register_prod {Y : Type} [CommMonoid Y] (B : Finset (Point N))
    (f : BlockId s r N → Y) :
    ∏ j ∈ registers s r B, f j =
      ∏ o ∈ B, (f (spineId s r o) * ∏ i, f (bankId o i)) := by
  rw [registers,prod_filter,Fintype.prod_sum_type,Fintype.prod_prod_type,prod_mul_distrib]
  congr 1
  · simp [registerHome,spineId]
  have he (o : Point N) :
      (∏ i : Rack d s r, (if o ∈ B then f (bankId o i) else 1)) =
        if o ∈ B then ∏ i, f (bankId o i) else 1 := by
    by_cases ho : o ∈ B <;> simp [ho]
  simp only [registerHome,← show ∀ o i, bankId o i = (Sum.inr (o,i) : BlockId s r N)
    from fun _ _ => rfl,he,← prod_filter]
  simp

theorem register_sum {Y : Type} [AddCommMonoid Y] (B : Finset (Point N))
    (f : BlockId s r N → Y) :
    ∑ j ∈ registers s r B, f j =
      ∑ o ∈ B, (f (spineId s r o) + ∑ i, f (bankId o i)) := by
  simpa using congrArg Multiplicative.toAdd (register_prod B (fun j => Multiplicative.ofAdd (f j)))

theorem partial_charge (σ : Board s r N) (Q : Finset (Point N)) :
    ∑ a ∈ fullCells s r Q,
      (building h hu hw N).magnetAt a (basis h hu hw N σ) =
      ∑ j ∈ registers s r Q, loadAt j (σ j) := by
  rw [register_sum,fullCells,sum_product,sum_comm]
  exact sum_congr rfl fun o _ => cell_load h hu hw σ o

end Atlas

end Exciton
