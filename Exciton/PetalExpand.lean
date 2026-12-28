module

public import Exciton.PetalDressed
public import Exciton.PetalRead

/-! An exact local polynomial for the sum over all marked microscopic contributions. -/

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

theorem blank_correction (hN : ∀ i, 3 ≤ N i) (hd : SignsAt h hu hw N D.δ) (n : ℕ) :
    D.correction n ∅ = 1 := (D.combined_local hN hd n).blank _ _

theorem split_correction (hN : ∀ i, 3 ≤ N i) (hd : SignsAt h hu hw N D.δ) (n : ℕ)
    (hb : Disjoint B B') (hs : Disjoint (nearby adjacent B) B') :
    D.correction n (B ∪ B') = D.correction n B * D.correction n B' :=
  (D.combined_local hN hd n).disjoint_activity (D.exterior_support hN n) _
    hb hs (clear_ears hb hs n)

theorem board_polynomial (hN : ∀ i, 3 ≤ N i) (hd : SignsAt h hu hw N D.δ) (n : ℕ)
    (hp : ∀ p, 1 + pulse (factorAt D.fees n) (D.regular n) ∅ p ≠ 0) :
    D.board n = D.freePart n * polynomial D.leading (D.correction n) := by
  rw [D.as_dressed]
  exact regroup (occupied_cover h hu hw) (D.marked hN hd n) (D.exterior_support hN n)
    D.exterior (D.difference n) hp

theorem polynomial_limit (hN : ∀ i, 3 ≤ N i) (hd : SignsAt h hu hw N D.δ)
    (ha : D.β*D.v^2 = D.a*U) (hk : D.width ≠ 0) (hl : Whole D.order) (m : ℕ)
    (hp : ∀ᶠ n in atTop, ∀ p, 1 + pulse (factorAt D.fees n) (D.regular n) ∅ p ≠ 0) :
    Tendsto (fun n => D.sourceWeight hN m *
      (D.freePart n * polynomial D.leading (D.correction n))) atTop (𝓝 (D.exactRead m)) := by
  apply (D.board_limit hN hd ha hk hl m).congr'
  filter_upwards [hp] with n hn
  rw [D.board_polynomial hN hd n hn]

end Scene

end Atlas

end Exciton
