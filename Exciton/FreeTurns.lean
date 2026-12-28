module

public import Exciton.Packing
public import Exciton.SplitTurns
public import Exciton.ShiftContact

/-! No two rotations touch a common hopping term. Exact formula including the exterior. -/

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

include h

theorem turns_comm (ha : i ∉ G.near j) : Commute (h.generator i) (h.generator j) := by
  obtain ⟨h₁,h₂⟩ := h.apart ha
  exact ((h.well j).pivot_commutes h₁.symm h₂.symm).symm

theorem turns_diff (hp : Packed G.near J) (hi : i ∈ J) (hj : j ∈ J) (hne : i ≠ j)
    (t β : ℝ) :
    Commute (t • h.generator i)
      (actBy (t • h.generator j) (D.thermal V β t) - D.thermal V β t) := by
  have ha := hp.far G.cover hi hj hne
  have hc := ((D.turns_comm h ha).smul_left t).smul_right t
  have h₀ : Commute (t • h.generator i) (actBy (t • h.generator j) D.total - D.total) := by
    have h₁ : Commute (h.generator j) (D.total-D.pairH G j) :=
      (h.well j).pivot_commutes ((h.total j).sub_right (Commute.refl _)) (h.other j)
    have h₂ := act_diff_comm hc (Or.inl ((h.apart ha).1.smul_left t))
    have he := act_add (t • h.generator j) (D.total-D.pairH G j) (D.pairH G j)
    rw [sub_add_cancel,act_trivial (h₁.smul_left t)] at he
    rw [he,show D.total-D.pairH G j + actBy (t • h.generator j) (D.pairH G j) - D.total =
      actBy (t • h.generator j) (D.pairH G j) - D.pairH G j by abel]
    exact h₂
  have hv (k : ι) : Commute (t • h.generator i) (actBy (t • h.generator j) (V k) - V k) := by
    apply act_diff_comm hc
    by_cases hik : i ∈ G.near k
    · have hjk : j ∉ G.near k := fun hk => disjoint_left.mp (hp hi hj hne)
        (G.cover.swap _ _ hik) (G.cover.swap _ _ hk)
      exact Or.inr ((h.apart hjk).2.smul_left _)
    exact Or.inl ((h.apart hik).2.smul_left _)
  rw [thermal,act_real,← smul_sub,bare,act_add,act_real,act_sum,add_sub_add_comm,
    ← smul_sub,← sum_sub_distrib]
  exact (h₀.add_right ((Commute.sum_right _ _ _ (fun k _ => hv k)).smul_right _)).smul_right _

def residue (β t : ℝ) (i : ι) :=
  actBy (t • h.generator i) (D.thermal V β t) - D.blend G V {i} β t

theorem turns_corner (hp : Packed G.near J) (hi : I ⊆ J) (β t : ℝ) :
    actBy (∑ i ∈ I, t • h.generator i) (D.blend G V (J \ I) β t) =
      D.blend G V J β t + ∑ i ∈ I, D.residue h β t i := by
  simp only [residue,blend_switch,sum_singleton]
  refine act_edges hi (fun i hi j hj hn =>
    ((D.turns_comm h (hp.far G.cover hi hj hn)).smul_left _).smul_right _)
    (fun i hi j hj hn => D.turns_diff h hp hi hj hn t β) ?_
  intro i hi j hj hn
  obtain ⟨h₁,h₂⟩ := h.apart (hp.far G.cover hi hj hn)
  exact ((h₂.smul_right _).sub_right ((D.second_comm G V j h₁ h₂).smul_right _)).smul_left _

end Layout

end Embed

end Exciton
