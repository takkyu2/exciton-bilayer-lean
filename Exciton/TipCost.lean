module

public import Exciton.MarkedBond

/-! Only one additional space-time site is charged for a marked contact. -/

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

variable {f : ℝ → ℝ → ℝ} {μ : ℝ}

variable {z : T → ℂ} {r₀ : ℝ}

variable {l : ι → ℂ}

open Expansion

open Ribbon Cascade
variable {M₀ : Mat (Fock Z)} {b' : ℝ}
open Rotation Orbital
variable {Λ : T → Mat (Fock Z)}
variable {ℰ 𝒜 𝒟 : Finset (Fin n × T)} {o : Fin n × T} {j₀ : Fin n}
variable {F : (Fin n × T) → ℂ}
variable {J : ι → Mat (Fock Z)} {ζ : ℂ}

def tipCap (L K : ℕ) (b : ℝ) := (radius L)^2 * (b + 8*K*b)

omit [Fintype ι] [Fintype T] [DecidableEq ι] in
theorem jab_bound (hK : ∀ a, Fintype.card (D.piece a).X ≤ K)
    (hw : ‖V i‖ ≤ b) (hd : |δ i| ≤ 2) :
    ‖jab G V D.localQ δ i‖ ≤ 8*K*b := by
  rw [jab,norm_smul,Complex.norm_real,Real.norm_eq_abs]
  refine (mul_le_mul hd (norm_bracket ..) (norm_nonneg _) (by norm_num)).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul
    (mul_le_mul_of_nonneg_left (D.q_bound hK _) (by norm_num)) hw (norm_nonneg _)
      (by positivity)) (by norm_num)).trans_eq ?_
  ring

omit [Fintype ι] [Fintype T] in
theorem tip_bound (hK : ∀ a, Fintype.card (D.piece a).X ≤ K)
    (hb : 0 ≤ b) (hw : Bound α g b) (hd : ∀ i, |δ i| ≤ 2)
    (hz : ‖ζ‖ ≤ 1) (hf : ∀ i, ‖F i‖ ≤ radius L) :
    ‖D.tip G (bundle α g 0) δ o ζ F j₀ i‖ ≤ tipCap L K b := by
  have hv := bundle_norm hw 0 i
  have hn : ‖note G (jab G (bundle α g 0) D.localQ δ) o j₀ i‖ ≤ 8*K*b := by
    unfold note
    split
    · exact D.jab_bound hK hv (hd i)
    rw [norm_zero]
    positivity
  rw [tip,hit,norm_smul,tipCap]
  apply mul_le_mul _ _ (norm_nonneg _) (sq_nonneg _)
  · rw [feed,norm_mul,sq]
    exact mul_le_mul (hf _) (hf _) (norm_nonneg _) (zero_le_one.trans (radius_gt _).le)
  refine (norm_add_le ..).trans (add_le_add hv ?_)
  rw [norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans hn

omit [DecidableEq ι] in
theorem tip_outside (hf : ∀ p ∉ 𝒟, F p = 1)
    (hi : i ∉ incident G (atTime (insert o 𝒟) j₀)) :
    D.tip G V δ o ζ F j₀ i = V i := by
  have h (a : T) (ha : a ∈ G.ends i) : (j₀,a) ∉ insert o 𝒟 :=
    fun hh => hi (in_incident.mpr ⟨a,atTime_mem.mpr hh,ha⟩)
  have hl := h (G.l i) (by simp [Links.ends])
  have hr := h (G.r i) (by simp [Links.ends])
  simp only [mem_insert,not_or] at hl hr
  simp [tip,hit,feed,hf _ hl.2,hf _ hr.2,note,hl.1]

end Layout


end Embed

end Exciton
