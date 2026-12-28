module

public import Exciton.LocatorBond
public import Exciton.LocatorKnots

/-! A change of one angle and two letters, before the number projection. -/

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

open Census Fragments
variable {P P' : Finset (BayPair h hu hw N ⊕ Place s r N)}
open scoped Classical

open Reservoir Knots
variable {K ε η ε' : ℝ}
variable {φ : BlockId s r N → ℂ}

omit [∀ i, NeZero (N i)] in
theorem symmetric_adjacent (hi : o ∈ adjacent o') : o' ∈ adjacent o := by
  rcases mem_union.mp hi with h₁ | h₁ <;> obtain ⟨i,_,rfl⟩ := mem_image.mp h₁
  · exact mem_union_right _ (mem_image.mpr ⟨i,mem_univ _,by simp [Torus.tip]⟩)
  exact mem_union_left _ (mem_image.mpr ⟨i,mem_univ _,by simp [Torus.tip]⟩)

theorem rotate_ratio (hN : ∀ i, 3 ≤ N i) {m : ℕ} (ha : 2*η*2^6 ≤ 1/64)
    (hc : D.Certified m K ε η) (hc' : ((D.turnTo φ).lettersAt C).Certified m K ε η)
    (hz : ‖D.z‖ ≤ 2) (i j k : Point N)
    (ht : ∀ o, o ≠ i → D.θ (spineId s r o) = φ (spineId s r o))
    (hs : ∀ o, o ≠ j → o ≠ k → D.C o = C o) :
    ‖((D.turnTo φ).lettersAt C).ratio hN m / D.ratio hN m - 1‖ ≤ 36*(2*η*2^6) := by
  rw [hc.restore hN hz,hc'.restore hN hz,
    show ((D.turnTo φ).lettersAt C).signal = D.signal from rfl,
    mul_div_mul_right _ _ (pow_ne_zero _ (show D.signal ≠ 0 from hc.fine.signal_ne hz))]
  let L := insert i (adjacent i)
  let J := insert j (insert k L)
  have hn : J.card ≤ 9 := by
    have h₁ := card_insert_le i (adjacent i)
    have h₂ := card_insert_le k L
    have h₃ := card_insert_le j (insert k L)
    have h₄ := adjacent_card i
    dsimp [J,L] at *
    omega
  apply (hc.stable hN hz).change_few (hc'.stable hN hz) ha hn
  intro n S he
  have hh : D.agrees φ (fringe S) := by
    intro o ho
    apply ht o
    rintro rfl
    rcases mem_union.mp ho with h₁ | h₁
    · exact disjoint_left.mp he (by simp [J,L]) h₁
    obtain ⟨a,ha',ha''⟩ := mem_biUnion.mp h₁
    exact disjoint_left.mp he (by simp [J,L,symmetric_adjacent ha'']) ha'
  rw [D.turn_cluster hh]
  exact (D.turnTo φ).cluster_same (fun o ho => hs o
    (by rintro rfl; exact disjoint_left.mp he (by simp [J]) ho)
    (by rintro rfl; exact disjoint_left.mp he (by simp [J]) ho)) n

end Scene

end Atlas

end Exciton
