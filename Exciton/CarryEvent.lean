module

public import Exciton.CarrySign
public import Exciton.CarryPart

/-! A transfer on an individual contact is a positive summand of the negative physical exchange. -/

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

open Kraus
variable {J : Finset ι}

def matched (G : Links T ι) (g : Net Z R) (α : R → ι) (i : ι) (u : ℝ) :=
  UniformColor (D.p₁ G i) (D.p₂ G i) g α i
    (D.piece (G.l i)).left (D.piece (G.r i)).left u

def concord (G : Links T ι) (g : Net Z R) (α : R → ι) (J : Finset ι) :=
  ∀ i ∈ J, ∃ u, D.matched G g α i u

abbrev Ends (G : Links T ι) (i : ι) := D.Spin (G.l i) × D.Spin (G.r i)

def event (G : Links T ι) (i : ι) (s r : D.Ends G i) :=
  D.unit (G.l i) s.1 r.1 * D.unit (G.r i) s.2 r.2

omit [Fintype T] [Fintype ι] [DecidableEq ι] in
theorem carry_event (G : Links T ι) (i : ι) (s r : D.Ends G i) : Carrier (D.event G i s r) :=
  (local_unit _ _ _ _).mul (local_unit _ _ _ _)

omit [Fintype T] [Fintype ι] [Fintype Z] in
theorem score_sign (hc : D.matched G g α i u) (s r : D.Ends G i) :
    0 ≤ -(D.spinMatrix G g α i u 0) s r := by
  let l := D.piece (G.l i)
  let p := D.piece (G.r i)
  unfold matched at hc
  simp only [spinMatrix,phasedLaw,Virtual.phase,Complex.ofReal_zero,zero_mul,
    Complex.exp_zero,inv_one,one_pow,sub_self,zero_smul,add_zero]
  exact law_sign l.positive l.two p.positive p.two hc.aligned s r

omit [Fintype T] [Fintype ι] in
theorem one_second (hr : Routed D.label G g α) (hc : D.matched G g α i u)
    (s r : D.Ends G i) :
    Part ((-(D.spinMatrix G g α i u 0) s r) • D.event G i s r)
      (-D.second G (bundle α g 0) i) := by
  rw [D.site_form hr hc (zero_phases _ _ _ _ _),joinOp]
  simp only [← Finset.sum_neg_distrib,← neg_smul]
  have hp (a b : D.Ends G i) :=
    (D.carry_event G i a b).weight (D.score_sign hc a b)
  exact (chosen (fun j _ => hp s j) (mem_univ r)).trans
    (chosen (fun k _ => Kraus.all fun j _ => hp k j) (mem_univ s))

end Layout

end Embed

end Exciton
