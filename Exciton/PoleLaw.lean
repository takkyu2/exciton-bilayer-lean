module

public import Exciton.PoleInverse

/-! Unconditional weak-coupling exchange law for fixed connected alternating islands of minimal nullity. -/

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

variable {A₁ A₂ P₁ : Mat (Fock X)} {B₁ B₂ P₂ : Mat (Fock Y)}
    {δ ρ : ℝ}

variable {i : Magnet.Band L} {j : Magnet.Band O'}
    {V T : Mat (Both X Y)} {ε : ℝ}


def scaledBond (h : Connected g U) (k : Connected f U)
    (hx : Lᶜ.card < L.card) (hy : O'ᶜ.card < O'.card) (C : Matrix X Y ℂ) :=
  U * (Virtual.bond h k hx hy C).re * width L * width O' / 2

theorem exchange_law (hg : Proper g) (hs : Alternating g L) (hr : Minimal g L)
    (hf : Proper f) (ks : Alternating f O') (kr : Minimal f O')
    (hc : Aligned L O' C 1) (hx : Lᶜ.card < L.card) (hy : O'ᶜ.card < O'.card) :
    ∃ R : ℝ, (∀ a b : ℝ, 0 < a → MinWeight g a → MinWeight f a →
      (∀ x, weightAt g x ≤ b) → (∀ y, weightAt f y ≤ b) →
      a*R ≤ sizeSq (restricted g f C) ∧ sizeSq (restricted g f C) ≤ b*R) ∧
    ∀ ε > 0, ∃ δ > 0, ∀ U : ℝ, U ≤ δ → ∀ h : Connected g U, ∀ k : Connected f U,
      |scaledBond h k hx hy C - R| < ε := by
  obtain ⟨B,hb,he⟩ := sylvester_exists g f C
  refine ⟨rate g f C B,fun _ _ ha h₁ h₂ k₁ k₂ => rate_bounds ha h₁ h₂ k₁ k₂ hb he,
    fun ε hε => ?_⟩
  obtain ⟨d,hd,ht⟩ := exchange_asymptotic hg hs hr hf ks kr hc hx hy he
    (show 0 < 2*ε by positivity)
  refine ⟨d,hd,fun U hu h k => ?_⟩
  have hz := (Complex.abs_re_le_norm _).trans_lt (ht U hu h k)
  simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,zero_mul,sub_zero] at hz
  unfold scaledBond
  rw [abs_lt] at hz ⊢
  constructor <;> linarith

theorem exchange_scale (hg : Proper g) (hs : Alternating g L) (hr : Minimal g L)
    (hf : Proper f) (ks : Alternating f O') (kr : Minimal f O')
    (hc : Aligned L O' C 1) (hx : Lᶜ.card < L.card) (hy : O'ᶜ.card < O'.card)
    (ha : 0 < a) (hb : 0 < b) (h₁ : MinWeight g a) (h₂ : MinWeight f a)
    (k₁ : ∀ x, weightAt g x ≤ b) (k₂ : ∀ y, weightAt f y ≤ b) (hn : restricted g f C ≠ 0) :
    ∃ δ > 0, ∀ U : ℝ, U ≤ δ → ∀ h : Connected g U, ∀ k : Connected f U,
      sizeSq (restricted g f C) / (2*b) ≤ scaledBond h k hx hy C ∧
        scaledBond h k hx hy C ≤ 2*sizeSq (restricted g f C) / a := by
  obtain ⟨R,hR,he⟩ := exchange_law hg hs hr hf ks kr hc hx hy
  obtain ⟨hl,hu⟩ := hR a b ha h₁ h₂ k₁ k₂
  have hp := pos_of_mul_pos_right ((lt_of_not_ge (mt sizeSq_zero hn)).trans_le hu) hb.le
  obtain ⟨d,hd,ht⟩ := he (R/2) (by positivity)
  refine ⟨d,hd,fun U hU h k => ?_⟩
  have hw := abs_lt.mp (ht U hU h k)
  constructor
  · rw [div_le_iff₀ (by positivity : 0 < 2*b)]
    nlinarith [mul_le_mul_of_nonneg_left (show R/2 ≤ scaledBond h k hx hy C by linarith) hb.le]
  rw [le_div_iff₀ ha]
  nlinarith [mul_le_mul_of_nonneg_left (show scaledBond h k hx hy C ≤ 2*R by linarith) ha.le]

end Fermi

end Exciton
