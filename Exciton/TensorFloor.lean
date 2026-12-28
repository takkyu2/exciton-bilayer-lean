module

public import Exciton.TensorAxis
public import Exciton.TensorShare

/-! A pointwise, rather than averaged, ODLRO criterion from the polarization of the highest weight. -/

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

theorem tensor_re (h : Connected g U) (hs : Alternating g L)
    (hx : x ∈ L) (hy : y ∈ L) (hne : x ≠ y) (hsz : Lᶜ.card+1 < L.card)
    (hl : Lᶜ.card ≤ m) (hr : m ≤ L.card) {R : Mat (Fixed X L.card)}
    (hu : UnitState g U R) :
    (groundG g m U x y).re = (1-2*share L m) * (groundG g L.card U x y).re +
      share L m*(readAt R (vertical L.card x y)).re := by
  have he := congrArg Complex.re (tensor_profile h hs hx hy hne hsz hl hr hu)
  rw [cross_re g (hr.trans (card_le_univ _)) U] at he
  have h₁ := cross_re g (card_le_univ L) U x y
  simp [Complex.mul_re,Complex.mul_im] at he
  rw [h₁] at he
  linarith

theorem high_pair (h : Connected g U) (hs : Alternating g L)
    (hx : x ∈ L) (hy : y ∈ L) (hne : x ≠ y) (hsz : Lᶜ.card+1 < L.card)
    (hl : (Lᶜ.card:ℝ) + ρ*Fintype.card X ≤ m)
    (hr : (m:ℝ) + ρ*Fintype.card X ≤ L.card) (hp : 0 < ρ)
    {R : Mat (Fixed X L.card)} (hu : UnitState g U R)
    (hx' : 2/3 ≤ (polarization R x).re) (hy' : 2/3 ≤ (polarization R y).re) :
    ρ^2 / 3 ≤ (groundG g m U x y).re := by
  obtain ⟨ha,hb⟩ := open_spin hl hr hp hsz
  obtain ⟨h₁,h₂⟩ := share_bounds hl hr hp hsz
  have h₃ := ground_sign h.proper (card_le_univ L) h.repels.le x y
  have h₄ : 1/3 ≤ (readAt R (vertical L.card x y)).re := by linarith [vertical_lower hu x y]
  rw [tensor_re h hs hx hy hne hsz ha.le hb.le hu]
  linarith [mul_nonneg (sub_nonneg.mpr h₂) h₃,mul_le_mul h₁ h₄ (by norm_num)
    ((sq_nonneg _).trans h₁)]

theorem top_exists (h : Connected g U) (hs : Alternating g L)
    (hsz : Lᶜ.card < L.card) (hsplit : 3*Lᶜ.card ≤ L.card) {R : Mat (Fixed X L.card)}
    (hu : UnitState g U R) :
    ∃ x ∈ L, 2/3 ≤ (polarization R x).re := by
  obtain ⟨x,hx,hx'⟩ := port_exists h hs hsz
  have hp := (Complex.pos_iff.mp (port_pos h hsz x)).1
  have h₁ : 3*(Lᶜ.card:ℝ) ≤ L.card := by exact_mod_cast hsplit
  refine ⟨x,hx,?_⟩
  rw [top_polar h hs hx hsz hu]
  nlinarith

end Magnet

end Exciton
