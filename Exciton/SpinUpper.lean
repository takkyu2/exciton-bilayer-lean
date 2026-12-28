module

public import Exciton.GroupCharge
public import Exciton.NeighborBound
public import Exciton.Untax

/-! Unconditional upper comparison with the same canonical spin partition function. -/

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

def rate (p K : ℕ) (x b γ : ℝ) (d : ℕ) := ratioAt (p*(K+1)) K x b γ d

theorem rate_ge (p K : ℕ) (x b γ : ℝ) (d : ℕ) : 0 ≤ rate p K x b γ d := by
  unfold rate ratioAt
  positivity

theorem spin_upper [Nonempty T] (h : Routed D.label G g α) (hθ : D.Phases G g α θ δ ϕ)
    (hd : G.Degree d) (hg : D.uniform γ) (hb : 0 ≤ b) (hw : Bound α g b)
    (hK : ∀ a, Fintype.card (D.piece a).X ≤ K) (hm : D.margin m p)
    (ht : |t| ≤ hoppingRadius γ b d) (he : 0 ≤ β) (hν : 0 ≤ ν)
    (hs : Real.exp (-ν)*rate p K (β*t^2) b γ d ≤ 1/2) :
    Real.exp (β * D.offset) * Exciton.Z (D.assemble g t) m U β (D.twist θ) (-(D.twist θ)) ≤
      Real.exp (β * (Fintype.card ι * remainder b γ (2*d) t)) *
        (defectCost K ν (β/2) γ ^ Fintype.card T *
          ((1 + 4 * (Real.exp (-ν) * rate p K (β*t^2) b γ d)) *
            D.spinZ m (D.network G g α δ ϕ) (β*t^2))) := by
  obtain ⟨hu,hl⟩ := D.neighbor h hθ hg hd hw (β*t^2) hK hm
  refine (D.soft_upper h hθ hd hg hb hw hK m ht he hν).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
      (pow_nonneg (defectCost_pos _ _ _ _).le _)) (Real.exp_pos _).le)
  rw [D.weighted_sum]
  exact untax (fun n => D.spinZ_ge h hθ n _) (rate_ge _ _ _ _ _ _) hs hu hl D.last

end Layout

end Embed

end Exciton
