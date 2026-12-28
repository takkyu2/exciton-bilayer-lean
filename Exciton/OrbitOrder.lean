module

public import Exciton.OrbitMove

/-! A pointwise order theorem from a covering orbit of the majority sublattice. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Magnet

open Cold
open scoped ComplexOrder ComplexConjugate Kronecker
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {A B C D K : Mat I} {V : Mat J} {v : J → ℂ} {r : ℝ}
open Spread Weak
variable {X E : Type} [Fintype X] [DecidableEq X] [Fintype E] {m : ℕ}
    {g : Net X E} {U e : ℝ} {M : Mat (Fixed X m)} {x y z : X} {a b : Fixed X m}
variable {s t : Finset X} {c : Fixed X (m+1)} {σ : X → ℂ}

variable {L : Finset X}
variable {F T : Mat (Finset X)} {v' : Fock X → ℂ}

variable {N : Mat (Fixed X (m+1))} {P' : Mat (Fixed X (m+2))}

variable {ρ : ℝ}

open Filter Topology
variable {d k : ℕ} {t v : ℝ}

def RecurrentOrbit (g : Net X E) (L : Finset X) (k : ℕ) :=
  ∀ z ∈ L, ∀ x y, ∃ u ∈ L, ∃ w ∈ L,
    u ≠ w ∧ replica g z u ∧ replica g z w ∧ Walk g k x u ∧ Walk g k y w

theorem orbit_order (h : Connected g U) (hs : Alternating g L)
    (hd : Sparse g univ d) (ht : 0 ≤ t) (hw : ∀ i, |g.amp i| ≤ t)
    (hv : 0 < v) (hh : ∀ i, v ≤ g.amp i)
    (hsz : Lᶜ.card+1 < L.card) (hsplit : 3*Lᶜ.card ≤ L.card)
    (hl : (Lᶜ.card:ℝ) + ρ*Fintype.card X ≤ m)
    (hr : (m:ℝ) + ρ*Fintype.card X ≤ L.card) (hp : 0 < ρ)
    (hc : RecurrentOrbit g L k) (x y : X) :
    transported ρ U t v d k ≤ (groundG g m U x y).re := by
  have hm := (open_spin hl hr hp hsz).2.le.trans (card_le_univ _)
  have H := h.unit (card_le_univ L)
  obtain ⟨z,hz,hhz⟩ := top_exists h hs (by omega : Lᶜ.card < L.card) hsplit H
  obtain ⟨u,hu,w,hv',hn,h₁,h₂,h₃,h₄⟩ := hc z hz x y
  apply ground_move h hm hd ht hw hv hh hn h₃ h₄
  exact high_pair h hs hu hv' hn hsz hl hr hp H
    (by rwa [h₁.polarized h (card_le_univ L) H]) (by rwa [h₂.polarized h (card_le_univ L) H])

end Magnet

end Exciton
