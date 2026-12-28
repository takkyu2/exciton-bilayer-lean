module

public import Exciton.DewHeat

/-! Separate a marked contact set from all unmarked exchange interactions and isolated islands. -/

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

open Expansion
variable {ρ : ℝ} {Y : Finset ι}


variable {ε : ℝ} {c₀ : ℕ} {Ω : Finset ι}

variable (h : Parts D.total (D.pairH G) (D.pairP G) V G.near (2*d) γ b)
variable {z : ι → ℂ} {R₀ : ℝ}

def contactCore (G : Links T ι) (V : ι → Mat (Fock Z)) (F I : Finset ι) (β t : ℝ) :=
  (-β) • ((∑ a ∈ footprint G F, D.A a) + t • ∑ i ∈ I, V i) + D.gain G V (β*t^2) (F \ I)

omit [Fintype Z] [DecidableEq Z] in
theorem mutes (V : ι → Mat (Fock Z)) (hi : I ⊆ F) :
    mute (F \ I) (mute Fᶜ V) = mute Iᶜ V := by
  funext i
  by_cases h : i ∈ I
  · simp [mute,h,hi h]
  by_cases e : i ∈ F <;> simp [mute,h,e]

theorem core_form (G : Links T ι) (V : ι → Mat (Fock Z)) (hi : I ⊆ F) (β t : ℝ) :
    D.dropOutside G (mute Fᶜ V) F (F \ I) β t = D.contactCore G V F I β t := by
  have he : D.gain G (mute Fᶜ V) (β*t^2) (F \ I) = D.gain G V (β*t^2) (F \ I) := by
    refine congrArg ((-(β*t^2)) • ·) (sum_congr rfl ?_)
    intro i h
    simp only [second,mute,ite_eq_right (notMem_compl.mpr (mem_sdiff.mp h).1)]
  rw [dropOutside,blend,he,mutes _ hi,thermal,bare,total,← sum_add_sum_compl (footprint G F),
    thaw,mute_sum,compl_compl,contactCore]
  module

theorem blend_decompose (G : Links T ι) (V : ι → Mat (Fock Z)) (hi : I ⊆ F) (β t : ℝ) :
    D.blend G V Iᶜ β t = -(D.thaw G β F) +
      (D.contactCore G V F I β t + D.gain G V (β*t^2) Fᶜ) := by
  have hh : Disjoint (F \ I) Fᶜ := disjoint_left.mpr fun _ h h' =>
    mem_compl.mp h' (mem_sdiff.mp h).1
  have he : Iᶜ = (F \ I) ∪ Fᶜ := by ext; simp; grind
  rw [blend,thermal,bare,mute_sum,compl_compl,total,← sum_add_sum_compl (footprint G F),
    thaw,contactCore,he,gain,sum_union hh,gain,gain]
  module

end Layout

end Embed

end Exciton
