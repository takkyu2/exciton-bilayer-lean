module

public import Exciton.TreeExchange

/-! External exchange between the end sites of two arms, for one or two physical contacts. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Grove

open Fermi Cold Weak Magnet Virtual
open scoped ComplexOrder ComplexConjugate MatrixOrder Kronecker
variable {T K : Type} [Fintype T] [DecidableEq T] [Fintype K] [DecidableEq K]
    {t U a b : ℝ}


namespace Blocks
variable {S : Tree T K} (G : Blocks S) {v : Node T K → ℂ}

variable {x y : Node T K}

theorem Rates.weaken {ht : 0 < t} {C : Mat (Node T K)} {c d : ℝ}
    (h : Rates S ht C a b) (hl : c ≤ a) (hr : b ≤ d) :
    Rates S ht C c d := by
  obtain ⟨δ,hδ,he⟩ := h
  exact ⟨δ,hδ,fun U hu hU => ⟨hl.trans (he U hu hU).1,(he U hu hU).2.trans hr⟩⟩

theorem single (ht : 0 < t) (ha : 0 < a) (hb : 0 < b) (hw : G.Wide a) (hh : G.Short b)
    (hx : x ∈ majority T K) (hy : y ∈ majority T K) :
    Rates S ht (Matrix.single x y 1) (a/(4*b^2)) (8*b/a^2) := by
  obtain ⟨h₁,h₂⟩ := G.bound ht ha hb hw hh hx
  obtain ⟨k₁,k₂⟩ := G.bound ht ha hb hw hh hy
  rw [show a/(4*b^2) = a*(1/b*(1/b))/4 by ring,show 8*b/a^2 = 2*b*(2/a*(2/a)) by ring]
  apply G.control ht ha hb hw hh (aligned_single hx hy) (by positivity)
  · rw [one_size]
    exact mul_le_mul h₁ k₁ (by positivity) (weight_ge _ _)
  rw [one_size]
  exact mul_le_mul h₂ k₂ (weight_ge _ _) (by positivity)

theorem double (ht : 0 < t) (ha : 0 < a) (hb : 0 < b) (hw : G.Wide a) (hh : G.Short b)
    (hx : x ∈ majority T K) (hy : y ∈ majority T K) :
    Rates S ht (doubleTip x y) (a/(2*b^2)) (32*b/a^2) := by
  obtain ⟨h₁,h₂⟩ := G.bound ht ha hb hw hh hx
  obtain ⟨k₁,k₂⟩ := G.bound ht ha hb hw hh hy
  rw [show a/(2*b^2) = a*((1/b)^2+(1/b)^2)/4 by ring,
    show 32*b/a^2 = 2*b*(2*((2/a)^2+(2/a)^2)) by ring]
  apply G.control ht ha hb hw hh (double_align _ _ _) (by positivity)
  · apply le_trans _ (doubleTip_bounds _ _ _).1
    exact add_le_add (pow_le_pow_left₀ (by positivity) h₁ _) (pow_le_pow_left₀ (by positivity) k₁ _)
  apply le_trans (doubleTip_bounds _ _ _).2
  exact mul_le_mul_of_nonneg_left (add_le_add (pow_le_pow_left₀ (weight_ge _ _) h₂ _)
    (pow_le_pow_left₀ (weight_ge _ _) k₂ _)) (by norm_num)

end Blocks

end Grove

end Exciton
