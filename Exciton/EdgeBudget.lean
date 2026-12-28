module

public import Exciton.SpinUpper

/-! Put the extensive conjugation error on a per-component basis. -/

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

theorem link_count (hd : G.Degree d) : Fintype.card ι ≤ Fintype.card T * d := by
  classical
  have hu : univ ⊆ univ.biUnion G.starAt :=
    fun i _ => mem_biUnion.mpr ⟨G.l i,mem_univ _,G.in_star.mpr (by simp [Links.ends])⟩
  have hh := (card_le_card hu).trans (card_biUnion_le.trans (sum_le_sum fun a _ => hd a))
  simpa only [card_univ,sum_const,smul_eq_mul] using hh

theorem edge_error (hd : G.Degree d) (he : β*t^2=x) (hx : 0 < x) (hg : 0 < γ) (hb : 0 ≤ b) :
    β * (Fintype.card ι * remainder b γ (2*d) t) ≤
      Fintype.card T * (x*d*overhead (2*b/γ) b (2*d) * |t|) := by
  have hc : 0 ≤ overhead (2*b/γ) b (2*d) := by unfold overhead; positivity
  calc
    _ = (Fintype.card ι:ℝ) * (x*overhead (2*b/γ) b (2*d)*|t|) := by
      rw [remainder,← he,← sq_abs]
      ring
    _ ≤ ((Fintype.card T:ℝ)*d) * (x*overhead (2*b/γ) b (2*d)*|t|) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast link_count hd) (by positivity)
    _ = _ := by ring

end Layout

end Embed

end Exciton
