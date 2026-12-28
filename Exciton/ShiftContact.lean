module

public import Exciton.FocusPath

/-! Isolating one contact in an arbitrary mixture of hopping and exchange. -/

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

theorem muted_parts (h : Parts D.total (D.pairH G) (D.pairP G) V G.near (2*d) γ b)
    (B : Finset ι) :
    Parts D.total (D.pairH G) (D.pairP G) (mute B V) G.near (2*d) γ b := by
  refine ⟨h.well,h.positive,h.adj,h.total,?_,h.pair,h.cover,h.degree,?_,h.size,?_,?_⟩
  · intro i
    unfold mute
    split
    · exact Commute.zero_left _
    exact h.other i
  · intro i j hij
    obtain ⟨hh,hv⟩ := h.away i j hij
    by_cases hj : j ∈ B
    · simp [mute,hj]
    simp only [mute,ite_eq_right hj]
    refine ⟨hh,?_⟩
    split
    · exact Commute.zero_left _
    exact hv
  · intro i
    unfold mute
    split
    · simpa using h.size
    exact h.bounded i
  intro i j
  obtain ⟨S,h₁,h₂,h₃,h₄,h₅,h₆⟩ := h.parity i j
  refine ⟨S,h₁,h₂,h₃,h₄,?_,fun hn => ?_⟩
  · unfold mute
    split
    · simp [Flips]
    exact h₅
  unfold mute
  split
  · exact Commute.zero_right _
  exact h₆ hn

def switchCost (G : Links T ι) (V : ι → Mat (Fock Z)) (β t : ℝ) (i : ι) :=
  (β*t) • V i - (β*t^2) • D.second G V i

theorem blend_switch (G : Links T ι) (V : ι → Mat (Fock Z)) (J : Finset ι) (β t : ℝ) :
    D.blend G V J β t = D.thermal V β t + ∑ i ∈ J, D.switchCost G V β t i := by
  rw [blend,thermal,thermal,gain,bare,bare,mute_sum,← sum_sdiff (subset_univ J)]
  simp only [switchCost,sum_sub_distrib,← Finset.smul_sum]
  module

theorem blend_union (G : Links T ι) (V : ι → Mat (Fock Z)) (hd : Disjoint B J) (β t : ℝ) :
    D.blend G V (B ∪ J) β t =
      D.blend G (mute B V) J β t + D.gain G V (β*t^2) B := by
  have he : mute (B ∪ J) V = mute J (mute B V) := by
    funext i
    by_cases hj : i ∈ J <;> simp [mute,hj]
  have hf : ∑ i ∈ J, D.second G (mute B V) i = ∑ i ∈ J, D.second G V i :=
    sum_congr rfl fun i hi => by simp [second,mute,disjoint_right.mp hd hi]
  rw [blend,blend,he,gain,gain,gain,hf,sum_union hd,smul_add]
  abel

end Layout

end Embed

end Exciton
