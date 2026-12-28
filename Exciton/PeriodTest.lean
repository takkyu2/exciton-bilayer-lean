module

public import Exciton.Tagged
public import Exciton.Gauge

/-! An algebraic detector of all vector potentials with nonzero periods. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Winding

open Filter Topology Spread Weak Magnet
open scoped ContDiff ComplexOrder ComplexConjugate Kronecker
variable {X E : Type} [Fintype X] [DecidableEq X] [Fintype E] {g : Net X E}
    {m : ℕ} {U β : ℝ} {A : E → ℝ} {x y z : X} {e : E} {a b : ℝ}

theorem tagged_reach (h : Connected g U) (ho : Ordinary g) (m : ℕ) (A : E → ℝ)
    (x y : X) : ∃ a : ℝ, Tagged g m U A x y a ∧ (x = y → a = 0) := by
  have self (x : X) : Tagged g m U A x x 0 := by
    simp only [Tagged,mark_zero,one_smul]
    exact .number x
  obtain ⟨k,hk⟩ := h.linked x y
  induction hk with
  | stay k x => exact ⟨0,self x,fun _ => rfl⟩
  | @step k x z y hx _ ih =>
    by_cases he : x = y
    · subst y; exact ⟨0,self x,fun _ => rfl⟩
    have hs : ∃ a, Tagged g m U A x z a := by
      obtain ⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := hx
      · exact ⟨_,(tagged_edge h.proper m U A ho (h.positive e)).reversed⟩
      exact ⟨_,tagged_edge h.proper m U A ho (h.positive e)⟩
    obtain ⟨a,ha⟩ := hs
    obtain ⟨b,hb,_⟩ := ih
    refine ⟨a+b,?_,fun h => (he h).elim⟩
    simpa only [Tagged,ite_eq_right he,sub_zero] using ha.relay hb

def CircuitTest (g : Net X E) (m : ℕ) (U : ℝ) (A : E → ℝ) :=
  ∃ x y : X, x ≠ y ∧ ∃ a : ℝ, a ≠ 0 ∧ Test (path g m U A) (observations X m)
    (fun s => mark a s • (O m x x - O m y y))

theorem tagged_unique (hn : ¬ CircuitTest g m U A) (hne : x ≠ y)
    (h : Tagged g m U A x y a) (k : Tagged g m U A x y b) : a = b := by
  by_contra ha
  refine hn ⟨x,y,hne,a + -b,sub_ne_zero.mpr ha,?_⟩
  simpa only [ite_true] using h.relay k.reversed

theorem test_of_period [Nonempty X] (h : Connected g U) (ho : Ordinary g) (m : ℕ)
    (ha : ¬ ∃ f, A = grad g f) : CircuitTest g m U A := by
  by_contra hn
  let z : X := Classical.arbitrary X
  choose f hf hz using fun x => tagged_reach h ho m A x z
  apply ha
  refine ⟨f,funext fun e => ?_⟩
  let x := g.dst e
  let y := g.src e
  have hxy : x ≠ y := h.proper e
  have he : Tagged g m U A x y (A e) := tagged_edge h.proper m U A ho (h.positive e)
  have ht := (hf x).relay (hf y).reversed
  rw [ite_eq_right hxy,sub_zero] at ht
  exact tagged_unique hn hxy he ht


end Winding

end Exciton
