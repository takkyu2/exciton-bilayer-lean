module

public import Exciton.SpinChange
public import Exciton.SpinTrace

/-! Representation of a physical operator on the entire low band, via the physical matrix units. -/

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

def MovesAs (M : Mat (Fock Z)) (H : Mat D.Config) :=
  ∀ u v, M * D.spinUnit u v = ∑ w, H w u • D.spinUnit w v

def paired (a c : T) (V : Mat (D.Spin a × D.Spin c)) : Mat D.Config :=
  Matrix.of fun w u =>
    ∑ i, if D.putTwo u a c i = w then V i (u a,u c) else 0

theorem paired_action (hac : a ≠ c) (V : Mat (D.Spin a × D.Spin c)) :
    D.MovesAs (D.joinOp a c V) (D.paired a c V) := by
  intro u v
  rw [D.join_action u v hac]
  simp only [paired,of_apply,Finset.sum_smul]
  rw [sum_comm (f:=fun w i => (if D.putTwo u a c i = w then V i (u a,u c) else 0) •
    D.spinUnit w v)]
  simp [ite_smul]

variable {D}

theorem MovesAs.add (h : D.MovesAs M H) (k : D.MovesAs N H') :
    D.MovesAs (M+N) (H+H') := by
  intro u v
  simp only [Matrix.add_mul,h u v,k u v,Matrix.add_apply,add_smul,sum_add_distrib]

theorem MovesAs.scale (h : D.MovesAs M H) (x : ℝ) :
    D.MovesAs (x • M) (x • H) := by
  intro u v
  rw [Matrix.smul_mul,h u v,Finset.smul_sum]
  exact sum_congr rfl fun w _ => by rw [Matrix.smul_apply,smul_assoc]

omit [DecidableEq ι] in
theorem MovesAs.sum {F : ι → Mat (Fock Z)} {G : ι → Mat D.Config}
    (h : ∀ i, D.MovesAs (F i) (G i)) :
    D.MovesAs (∑ i, F i) (∑ i, G i) := by
  intro u v
  simp only [Matrix.sum_mul,Matrix.sum_apply,Finset.sum_smul]
  simp_rw [fun i => h i u v]
  exact sum_comm

end Layout


end Embed

end Exciton
