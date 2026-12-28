module

public import Exciton.FreeTurns

/-! Uniform angle and local quadratic form bounds for a whole polydisc. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Embed

open Cold Weak Virtual Magnet Circuit
open scoped ComplexOrder ComplexConjugate MatrixOrder
variable {T ι Z R : Type} [Fintype T] [Fintype ι] [Fintype Z] [Fintype R]
    [DecidableEq T] [DecidableEq ι] [DecidableEq Z] {d : ℕ} {U γ b t β : ℝ}
variable {π : Z → T} {G : Links T ι} {g : Net Z R} {a : T} {i j : ι}
    {α : R → ι} {r : R} {θ : R → ℝ} {S : Mat (Finset Z)} {W : Mat (Fock Z)}

namespace Layout
variable (D : Layout T Z U)
variable {c : T}
variable {s : Finset T}
variable {M N : Mat (Fock Z)} {H H' : Mat D.Config}
variable {δ ϕ : ι → ℝ}
open Defect
variable {m k : ℕ} {ν η : ℝ}
variable {w x : ℝ} {V : ι → Mat (Fock Z)}
variable {K : ℕ}
variable {L p n : ℕ} {y : ℝ}

open Thermal
variable {u v τ : ℝ}
variable {C : ℝ}

open Ribbon
variable {J F I B : Finset ι} {g' : Net Z R}

variable (h : Parts D.total (D.pairH G) (D.pairP G) V G.near (2*d) γ b)

variable {z : ℂ}

include h
theorem single_degree (i : ι) : ({i} : Finset ι).card ≤ 2*d :=
  (card_le_card (singleton_subset_iff.mpr (h.cover.here i))).trans (h.degree i)

theorem small_turn (hz : ‖z‖*|t| ≤ focusRadius d γ b) (i : ι) :
    ‖z • (t • h.generator i)‖ ≤ 1 := by
  obtain ⟨hr,_,hc,_⟩ := focus_room d h.positive h.size
  have hg := h.positive
  have hb := h.size
  have hx : (1:ℝ) ≤ ↑(2*d:ℕ) := by
    have hh := D.single_degree h i
    rw [card_singleton] at hh
    exact_mod_cast hh
  rw [norm_smul,norm_smul,Real.norm_eq_abs,← mul_assoc]
  exact (mul_le_mul (hz.trans (le_add_of_nonneg_right hr.le))
    (((h.well i).pivot_norm (h.bounded i)).trans (le_mul_of_one_le_left (by positivity) hx))
    (norm_nonneg _) (by positivity)).trans hc

theorem small_residue (ht : |t| ≤ focusRadius d γ b) (hβ : 0 ≤ β)
    (hz : ‖z‖*|t| ≤ focusRadius d γ b) (i : ι) :
    symmPart (z • D.residue h β t i) ≤ (focusRadius d γ b + focusRadius d γ b) •
      D.pressureGuard (G.ends i) d β t γ b := by
  obtain ⟨hr,hs,hc,_⟩ := focus_room d h.positive h.size
  have ha := ht.trans (le_add_of_nonneg_right hr.le)
  have hg := h.positive
  have hb := h.size
  have hl := D.scale_guard h (D.single_degree h i) (ha.trans hs)
    ((mul_le_mul_of_nonneg_right ha (by positivity)).trans hc) hβ
  rw [sum_singleton,footprint,singleton_biUnion] at hl
  change Guard (D.residue h β t i) _ at hl
  have hm := D.guard_ge hβ hg hb (G.ends i) d t
  by_cases he : z = 0
  · rw [he,zero_smul,show symmPart (0 : Mat (Fock Z)) = 0 by simp [symmPart]]
    exact smul_nonneg (by positivity) hm
  have hi := smul_le_smul_of_nonneg_left
    (hl (z / ↑‖z‖) (by simp; exact div_self_le_one _)) (norm_nonneg z)
  rw [← symm_real,← Complex.coe_smul,smul_smul,mul_div_cancel₀ _ (by simp [he]),smul_smul] at hi
  exact hi.trans (smul_le_smul_of_nonneg_right (hz.trans (le_add_of_nonneg_right hr.le)) hm)

end Layout

end Embed

end Exciton
