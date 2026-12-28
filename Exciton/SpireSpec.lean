module

public import Exciton.Circle

/-! Approximation by a positive sum with uniform control on every angular second difference. -/

@[expose] public section
noncomputable section
open Finset Matrix
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {P N : ι → ℕ}
    [∀ i, NeZero (P i)] [∀ i, NeZero (N i)]
variable {K ρ : ι → ℝ} {ε : ℝ} {L : ℕ} {W : (Point N → ℝ) → ℝ}

def strainCost (u : Point N → ℝ) := ∑ i, ∑ a, (u i-u (tip (i,a)))^2

def Gentle (ε : ℝ) (H : (Point N → ℝ) → ℝ) :=
  ∀ t u : Point N → ℝ, |H (t+u)+H (t-u)-2*H t| ≤ ε * strainCost u

def BondLocal (ε : ℝ) (H : (Point N → ℝ) → ℝ) :=
  ∃ J : (Edge N → ℝ) → ℝ,
  (∀ t, H t = J (fun e => t e.1 - t (tip e))) ∧
  (∀ A e, J (A+Pi.single e (2*Real.pi)) = J A) ∧
  ∀ A : Edge N → ℝ, ∀ e f : Edge N, ∀ u v : ℝ,
    |(J (A+Pi.single f v+Pi.single e u) - J (A+Pi.single f v)) -
      (J (A+Pi.single e u) - J A)| ≤
    ε * ((3/4:ℝ)^distance e.1 f.1 + 1/Fintype.card (Point N)) * |u| * |v|

def Mixture (P : ι → ℕ) (K ρ : ι → ℝ) (ε : ℝ) (W : (Point N → ℝ) → ℝ) :=
  ∃ (n : ℕ) (_ : NeZero n) (c : ℝ), 0 < c ∧
    ∃ H : Fin n → (Point N → ℝ) → ℝ, (∀ j, Gentle ε (H j) ∧ BondLocal ε (H j)) ∧
      ∀ t, let s := c * Real.exp (-spinCost P K ρ t) * ∑ j, Real.exp (H j t)
           |W t - s| ≤ ε*s

theorem mass_error {α β m c d f x y : ℝ} (ha : 0 < α) (hb : 0 < β) (hc : 0 < c)
    (hd : 0 < d) (hf : 0 < f) (he : d = f*Real.exp (-x))
    (hh : |α*y/d - β*m| ≤ ε*(β*m)) :
    |y/c - (β*f/(α*c))*Real.exp (-x)*m| ≤ ε*((β*f/(α*c))*Real.exp (-x)*m) := by
  have hi := mul_le_mul_of_nonneg_right hh (show 0 ≤ d/(α*c) by positivity)
  rw [← abs_of_pos (show 0 < d/(α*c) by positivity),← abs_mul,
    abs_of_pos (show 0 < d/(α*c) by positivity)] at hi
  rw [he] at hi
  convert hi using 1
  · congr 1
    field_simp
  field_simp


theorem strain_nn (u : Point N → ℝ) : 0 ≤ strainCost u :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem BondLocal.mono {δ : ℝ} (h : BondLocal ε W) (he : ε ≤ δ) :
    BondLocal δ W := by
  obtain ⟨J,hJ,hp,hh⟩ := h
  refine ⟨J,hJ,hp,fun A e f u v => (hh A e f u v).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right he (by positivity)) (abs_nonneg _)) (abs_nonneg _)

omit [∀ i, NeZero (P i)] in
theorem Mixture.mono {δ : ℝ} (h : Mixture P K ρ ε W) (he : ε ≤ δ) :
    Mixture P K ρ δ W := by
  obtain ⟨n,hn,c,hc,H,h₁,h₂⟩ := h
  refine ⟨n,hn,c,hc,H,fun j => ⟨fun t u =>
    ((h₁ j).1 t u).trans (mul_le_mul_of_nonneg_right he (strain_nn u)),
    (h₁ j).2.mono he⟩,fun t =>
    (h₂ t).trans (mul_le_mul_of_nonneg_right he ?_)⟩
  positivity

end Torus

end Exciton
