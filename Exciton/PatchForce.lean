module

public import Exciton.PatchAway

/-! The compression onto the omitted ground spaces deletes precisely the contact terms. -/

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

variable {f : ℝ → ℝ → ℝ} {μ : ℝ}

omit [Fintype T] in
theorem patch_forced (hr : Routed D.label G g α) (θ : R → ℝ) (s : Finset T) (t : ℝ) :
    D.force s * D.patch G s (bundle α g θ) t * D.force s = 0 := by
  unfold patch
  rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc,Matrix.sum_mul,
    sum_eq_zero (f:=fun a => D.A a * D.force s) ?_,Matrix.mul_zero,zero_add,
    Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sum,Matrix.sum_mul]
  · suffices (∑ i ∈ incident G s, D.force s * bundle α g θ i * D.force s) = 0 by
      rw [this,smul_zero]
    refine sum_eq_zero fun i hi => ?_
    obtain ⟨a,ha,he⟩ := in_incident.mp hi
    have hleft := (D.force_comm (s:=s) fun c _ => D.proj_commute a c).eq.symm.trans (D.forced ha)
    calc
      _ = D.force s * (D.P a * bundle α g θ i * D.P a) * D.force s := by
        rw [Matrix.mul_assoc _ _ (D.P a),← Matrix.mul_assoc (D.force s) (D.P a),hleft,
          Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc,D.forced ha]
      _ = 0 := by rw [D.hop_free hr he θ,Matrix.mul_zero,Matrix.zero_mul]
  intro a ha
  rw [← D.forced ha,← Matrix.mul_assoc,(D.base a).well.low,Matrix.zero_mul]

theorem exterior_force (hr : Routed D.label G g α) (θ : R → ℝ) (s : Finset T)
    (β t : ℝ) (f : ℝ → ℝ → ℝ) :
    Commute (D.exterior G s (bundle α g θ) β t f) (D.force s) := by
  apply D.force_comm
  intro a ha
  unfold P
  rw [← (D.piece a).ship_proj]
  exact (D.exterior_idle hr ha _ θ β t f).symm

end Layout

end Embed

end Exciton
