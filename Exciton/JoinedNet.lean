module

public import Exciton.CounterFlow
public import Exciton.Reorder

/-! Two arbitrary strong graphs joined by all indicated weak contacts, in the original spinless model. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Virtual

open Magnet Cold Weak
open scoped ComplexOrder ComplexConjugate Kronecker
variable {X Y E R : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [Fintype E] [Fintype R] {g : Net X E} {f : Net Y R}
    {m n : ℕ} {U : ℝ} {L : Finset X} {O' : Finset Y} {C : Matrix X Y ℂ}

abbrev Wires (X Y E R : Type) := E ⊕ R ⊕ (X × Y)

def joinedNet (g : Net X E) (f : Net Y R) (C : Matrix X Y ℂ) (t : ℝ) :
    Net (X ⊕ Y) (Wires X Y E R) where
  dst := Sum.elim (Sum.inl ∘ g.dst) (Sum.elim (Sum.inr ∘ f.dst) (Sum.inl ∘ Prod.fst))
  src := Sum.elim (Sum.inl ∘ g.src) (Sum.elim (Sum.inr ∘ f.src) (Sum.inr ∘ Prod.snd))
  amp := Sum.elim g.amp (Sum.elim f.amp (fun e => t * (C e.1 e.2).re))

def across (θ : ℝ) : Wires X Y E R → ℝ :=
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun _ => θ))

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype E] [Fintype R] in
theorem proper_join (hg : Proper g) (hf : Proper f) (C : Matrix X Y ℂ) (t : ℝ) :
    Proper (joinedNet g f C t) := by
  rintro (i|i|i) <;> simp [joinedNet,hg _,hf _]

def orientedHop (i j : X ⊕ Y) := liftField (fields X Y i * (fields X Y j)ᴴ)

def motionOn (G : Net (X ⊕ Y) E) (A : E → ℝ) :=
  ∑ i, weight (G.amp i) (A i) • orientedHop (G.dst i) (G.src i)

def totalOne (g : Net X E) (f : Net Y R) :=
  oneWay g ⊗ₖ 1 + 1 ⊗ₖ oneWay f

def phase (θ : ℝ) := Complex.exp (θ * Complex.I)

theorem phase_ne (θ : ℝ) : phase θ ≠ 0 := Complex.exp_ne_zero _

theorem phase_star (θ : ℝ) : conj (phase θ) = (phase θ)⁻¹ := by
  simp [phase,← Complex.exp_conj,Complex.exp_neg]

theorem joint_motion (g : Net X E) (f : Net Y R) {δ : ℝ} (hc : Aligned L O' C δ)
    (t θ : ℝ) :
    motionOn (joinedNet g f C t) (across θ) =
      liftField (totalOne g f) + t • phase θ • liftField (bridge C) := by
  simp only [motionOn,joinedNet,across,Fintype.sum_sum_type,Fintype.sum_prod_type,
    Sum.elim_inl,Sum.elim_inr,Function.comp_apply,orientedHop,first_side,last_side,
    weight,Complex.ofReal_zero,zero_mul,Complex.exp_zero,mul_one,Complex.coe_smul,
    totalOne,oneWay,kron_sum_left,kron_sum_right,smul_kronecker,kronecker_smul,lift_add,
    lift_sum,lift_real,hc.expand,Finset.smul_sum]
  rw [add_assoc]
  congr 2
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [← Complex.coe_smul,← Complex.coe_smul,smul_smul,smul_smul,Complex.ofReal_mul,phase]
  congr 1; ring


end Virtual

end Exciton
