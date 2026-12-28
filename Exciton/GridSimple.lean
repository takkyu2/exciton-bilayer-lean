module

public import Exciton.GridRim

/-! No repeated bonds, including at the branch sites where three arms meet. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Atlas

open Grove Grove.Fan
variable {d : Bool} {s r : ℕ} [NeZero s] [NeZero r] {i j : ℕ} {b u : Bool}

variable {a a' : Arm d} {k k' : Fin (len s r)} {j₀ j₁ : Fin (2*r)}
  {p q : Spot} {t v : ℤ} {x y : Wood d s r}

variable {U w : ℝ} {e f : Twig d s r}

theorem simple_tree {T K : Type} (S : Tree T K) (w : ℝ) {e f : Link T K}
    (hs : (S.net w).src e = (S.net w).src f) (hd : (S.net w).dst e = (S.net w).dst f) :
    e = f := by
  rcases e with (i|i|i) <;> rcases f with (j|j|j) <;>
    simp [Tree.net,stem,joint,leaf] at hs hd ⊢
  · exact hd
  · subst j
    have ht := S.climbs i
    rw [hs] at ht
    omega
  · subst j
    have ht := S.climbs i
    rw [hs] at ht
    omega
  · exact hd
  exact hs

theorem twig_order (w : ℝ) (e : Twig d s r) :
    (timber d s r w).src e ∈ majority (Shaft (Arm d) s r) (Bud (Arm d) r) ∧
    (timber d s r w).dst e ∉ majority (Shaft (Arm d) s r) (Bud (Arm d) r) := by
  rcases e with (i|i|i) <;> simp [timber,Tree.net]

theorem twig_unique (h : Wide s r)
    (hs : position ((timber d s r w).src e) = position ((timber d s r w).src f))
    (hd : position ((timber d s r w).dst e) = position ((timber d s r w).dst f)) : e = f :=
  simple_tree (rods d s r) w (sites_unique h hs) (sites_unique h hd)

theorem twig_parity (h : Wide s r) :
    position ((timber d s r w).src e) ≠ position ((timber d s r w).dst f) := by
  intro he
  exact (twig_order w f).2 ((sites_unique h he) ▸ (twig_order w e).1)

end Atlas

end Exciton
