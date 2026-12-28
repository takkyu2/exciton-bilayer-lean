module

public import Exciton.SeaPolarLimit

/-! Convergence of the physical pair transfer matrix element normalized by its multiplet width. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Fermi

open Cold Weak Magnet Virtual Circuit
open scoped ComplexOrder ComplexConjugate MatrixOrder Kronecker
variable {X I J E : Type} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype E] {g : Net X E} {L : Finset X}
    {x y z : X} {U t b γ a : ℝ} {A B C P : Mat I} {K M N : Mat (Finset X)} {H : Mat (Fock X)}

open Thermal
variable {m n k : ℕ} {D : Mat (Fock X)}

variable {Y R : Type} [Fintype Y] [DecidableEq Y] [Fintype R]
    {f : Net Y R} {O' : Finset Y} {C B' : Matrix X Y ℂ} {Q : Mat (Both X Y)}

variable {B₀ C₀ : Matrix X Y ℂ} {r s : ℝ}


open Embed
variable {c ε : ℝ} {u : Magnet.Band L}

theorem at_north (h : Connected g U) (hs : Alternating g L) (hl : Lᶜ.card < L.card)
    (hx : x ∈ L) : polarization (h.vec (card_le_univ L)) x =
      port h hl x * (width L : ℂ) := by
  rw [spin_profile h hs hl hl.le le_rfl (h.unit _),← card_add_card_compl L,Nat.cast_add]
  rw [show 2*(L.card:ℂ)-(L.card+↑Lᶜ.card) = L.card-↑Lᶜ.card by ring]
  simp [width,color,hx]

theorem port_limit (hg : Proper g) (hs : Alternating g L) (hr : Minimal g L)
    (hl : Lᶜ.card < L.card) (hx : x ∈ L) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ U : ℝ, U ≤ δ → ∀ h : Connected g U,
      |(port h hl x).re * width L - weightAt g x| ≤ ε := by
  obtain ⟨d,hd,he⟩ := polar_limit hg hs hr hl.le x hε
  refine ⟨d,hd,fun U hu h => ?_⟩
  have hh := he U hu h
  rw [at_north h hs hl hx] at hh
  simpa using le_trans (Complex.abs_re_le_norm _) hh

theorem scaled_port (hg : Proper g) (hs : Alternating g L) (hr : Minimal g L)
    (hl : Lᶜ.card < L.card) (hx : x ∈ L) (ha : 0 < a)
    (h₁ : a ≤ weightAt g x) (h₂ : weightAt g x ≤ b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ U : ℝ, U ≤ δ → ∀ h : Connected g U,
      4/5*a ≤ (port h hl x).re * width L ∧ (port h hl x).re * width L ≤ 6/5*b := by
  obtain ⟨d,hd,he⟩ := port_limit hg hs hr hl hx (by positivity : 0 < a/5)
  refine ⟨d,hd,fun U hu h => ?_⟩
  obtain ⟨h₃,h₄⟩ := abs_le.mp (he U hu h)
  constructor <;> linarith

end Fermi

end Exciton
