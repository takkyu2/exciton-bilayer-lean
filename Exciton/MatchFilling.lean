module

public import Exciton.MatchSpec

/-! Include the rational sector when choosing the closed interval of field parameters. -/

@[expose] public section
noncomputable section
open Finset Matrix
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {P N : ι → ℕ}
    [∀ i, NeZero (P i)] [∀ i, NeZero (N i)]
variable {K ρ : ι → ℝ} {ε : ℝ} {L : ℕ} {W : (Point N → ℝ) → ℝ}

open Plateau
variable {p q j n l : ℕ} [NeZero q] {a : ι}
variable {U v ω δ B c tol b β : ℝ}

def skew (p q : ℕ) : ℝ := |2*(p:ℝ)-q| / q

omit [NeZero q] in
theorem skew_interior (hp : 0 < p) (hpq : p < q) (ha : 2*p ≠ q) :
    0 < skew p q ∧ skew p q < 1 := by
  have h : 2*(p:ℝ) ≠ q := by exact_mod_cast ha
  have h' : 0 < (p:ℝ) := by exact_mod_cast hp
  have hi : (p:ℝ) < q := by exact_mod_cast hpq
  have hq := h'.trans hi
  unfold skew
  exact ⟨div_pos (abs_pos.mpr (sub_ne_zero.mpr h)) (by positivity),
    (div_lt_iff₀ (by positivity)).mpr (abs_lt.mpr ⟨by linarith,by linarith⟩)⟩

theorem skew_eq {m V : ℕ} (h : m*q = V*p) :
    |2*(m:ℝ)-V| = skew p q * V := by
  have hq : 0 < (q:ℝ) := by exact_mod_cast NeZero.pos q
  have he : (m:ℝ)*q = V*(p:ℝ) := by exact_mod_cast h
  rw [skew,div_mul_eq_mul_div,eq_div_iff (by positivity : (q:ℝ) ≠ 0)]
  conv_lhs => rhs; rw [← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) q)]
  conv_rhs => rhs; rw [← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) V)]
  rw [← abs_mul,← abs_mul]
  congr 1
  linarith

theorem AlignmentWindow.shrink {w : Edge P → ℝ} {ω₀ δ₀ : ℝ}
    (h : AlignmentWindow P w U v ω₀ δ₀ B c tol b j n) (ho : ω₀ ≤ ω) (hd : δ₀ ≤ δ) :
    AlignmentWindow P w U v ω δ B c tol b j n := by
  obtain ⟨k,L,M,hk,hL,σ,hσ,h⟩ := h
  exact ⟨k,L,M,hk,hL,σ,hσ,fun a ha y hy =>
    h a ha y ⟨hd.trans hy.1,by linarith [hy.2]⟩⟩


end Torus

end Exciton
