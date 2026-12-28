module

public import Exciton.ReservoirLink
public import Exciton.ReservoirFlip

/-! Finite Heisenberg components, including the exceptional isolated sites, provide the reservoir law. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Reservoir

open Filter Topology
variable {t u r s b c B a F L H K ε : ℝ} {n m k : ℕ} {z w : ℂ}

open Coupled Virtual
open scoped ComplexOrder ComplexConjugate
variable {X E : Type} [Fintype X] [DecidableEq X] [Fintype E]
  {A : Mat X} {i j : X}

variable (α β : E → X)

def generator (b : ℝ) : Mat (Finset X) :=
  (2*b) • ∑ e, link (α e) (β e)

omit [Fintype X] in
theorem generator_ge (hb : 0 ≤ b) (i j : Finset X) : 0 ≤ generator α β b i j := by
  rw [generator,Matrix.smul_apply,Matrix.sum_apply]
  exact smul_nonneg (by positivity) (sum_nonneg fun k _ => link_nonneg ..)

theorem generator_flip (b : ℝ) (p q : Finset X) :
    generator α β b (invert X p) (invert X q) = generator α β b p q := by
  change generator α β b pᶜ qᶜ = _
  simp only [generator,Matrix.smul_apply,Matrix.sum_apply,link_flip]

theorem generator_bound (hb : 0 ≤ b) (he : Fintype.card E ≤ 3*Fintype.card X) :
    Bound (generator α β b) (18*b*Fintype.card X) := by
  have hh := Bound.sum (s:=univ) (fun i _ => link_bound (α i) (β i))
  apply (hh.real (2*b)).mono
  rw [abs_of_nonneg (by positivity : 0 ≤ 2*b),sum_const,nsmul_eq_mul,card_univ]
  have hk : (Fintype.card E:ℝ) ≤ 3*Fintype.card X := by exact_mod_cast he
  nlinarith [mul_nonneg hb (Nat.cast_nonneg (α:=ℝ) (Fintype.card X))]

def piece (b : ℝ) : Data where
  X := Finset X
  point := ordinate
  logWeight p := Real.log (exp (generator α β b) p p).re

theorem piece_balanced (b : ℝ) : (piece α β b).Balanced := by
  apply balanced_of _ (invert X) ordinate_flip
  intro i
  change Real.log (exp (generator α β b) (invert X i) (invert X i)).re = _
  rw [exp_invariant _ (generator_flip α β b)]
  rfl

theorem block [Nonempty X] (hb : 1 ≤ b) (he : Fintype.card E ≤ 3*Fintype.card X) :
    Block (piece α β b) (Fintype.card X) b := by
  have hp := zero_le_one.trans hb
  constructor
  · exact_mod_cast Fintype.card_pos (α:=X)
  · exact hb
  · change ((Fintype.card (Finset X)):ℝ) ≤ _
    rw [Fintype.card_finset,Nat.cast_pow,Nat.cast_ofNat,← mul_one (Fintype.card X:ℝ),
      Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _
  · exact ordinate_bound
  · exact log_diag (X:=Finset X) (generator_bound α β hp he) (generator_ge α β hp)
  · exact piece_balanced ..
  · refine ⟨(univ: Finset X),?_⟩
    change ordinate (univ:Finset X) = _
    rw [ordinate,card_univ]
    ring
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  refine ⟨({x} : Finset X),(∅ : Finset X),?_⟩
  change ordinate ({x}:Finset X) - ordinate (∅:Finset X) = 1
  norm_num [ordinate]

end Reservoir

end Exciton
