module

public import Exciton.SpinAxis

/-! The rotated contacts reproduce the nearest-neighbor motion with equal physical phases. -/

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

variable {z : T → ℂ} {r₀ : ℝ}

variable {l : ι → ℂ}

open Expansion

open Ribbon Cascade
variable {M₀ : Mat (Fock Z)} {b' : ℝ}
open Rotation Orbital
variable {Λ : T → Mat (Fock Z)}
variable {ℰ 𝒜 𝒟 : Finset (Fin n × T)} {o : Fin n × T} {j₀ : Fin n}
variable {F : (Fin n × T) → ℂ}
variable {J : ι → Mat (Fock Z)} {ζ : ℂ}
open scoped Kronecker
variable {x₁ x₂ : Z} {u₀ : ℝ}

def lead (g : Net Z R) (θ : R → ℝ) :=
  ∑ r, axial (g.dst r) (g.src r) (g.amp r) (θ r)

theorem lead_eq (hg : Proper g) (θ : R → ℝ) :
    lead g θ = forward g θ false - (forward g θ true)ᴴ := by
  rw [lead,forward,forward,conjTranspose_sum,← sum_sub_distrib]
  refine sum_congr rfl fun r _ => ?_
  rw [axial,psi_same,psi_same,hop_false,hop_true,ite_eq_right (hg r),zero_sub,
    conjTranspose_smul,conjTranspose_kronecker,conjTranspose_one,conjTranspose_neg,
    singleHop_adj,Complex.star_def,weight_conj,kronecker_neg,smul_neg,sub_neg_eq_add]
  have h0 (A : Mat (Finset Z)) : species A false = A ⊗ₖ 1 := by
    change A ⊗ₖ bar 1 = _
    rw [bar_one]
  have h1 (x y : Z) : species (singleHop x y) true = 1 ⊗ₖ singleHop x y := by
    change (1:Mat (Finset Z)) ⊗ₖ bar (singleHop x y) = _
    rw [bar_hop]
  rw [h0,h1]

omit [DecidableEq T] in
theorem lead_weak (g : Net Z R) (t : ℝ) (θ : R → ℝ) :
    lead (D.assemble g t) (D.twist θ) = motion D.dense 0 + t • lead g θ := by
  have he : lead D.dense 0 = motion D.dense 0 := by
    unfold lead motion
    refine sum_congr rfl fun i _ => ?_
    rw [show liftField (singleHop (D.dense.dst i) (D.dense.src i)) = bondOp _ _ from rfl,
      psi_bond,axial,Pi.zero_apply,neg_zero,smul_add]
  rw [← he]
  simp only [lead,Fintype.sum_sum_type,assemble,twist,Sum.elim_inl,Sum.elim_inr,Finset.smul_sum]
  congr 1
  refine sum_congr rfl fun r _ => ?_
  simp only [axial,weight,← Complex.coe_smul,Complex.ofReal_mul,mul_assoc,smul_add,mul_smul]

omit [Fintype T] in
theorem rotate_lead (hr : D.RouteAngle G α g θ δ) (s : ℝ) :
    D.rotate G (bundle α g 0) δ s = -(lead g (s • θ) + (lead g (s • θ))ᴴ) := by
  let B := fun r => actBy (s • D.blockAxis G δ (α r)) (link g 0 r)
  have he : D.rotate G (bundle α g 0) δ s = ∑ r, B r := by
    rw [← sum_fiberwise _ α B]
    refine sum_congr rfl fun i _ => ?_
    rw [bundle,act_sum]
    exact sum_congr rfl fun r hh => by simp only [B,(mem_filter.mp hh).2]
  rw [he,lead,conjTranspose_sum,← sum_add_distrib,← sum_neg_distrib]
  refine sum_congr rfl fun r _ => ?_
  simp only [B,link,blockAxis,Pi.zero_apply,D.axis_edge,Pi.smul_apply,smul_eq_mul,hr r]

theorem total_center (hg : Proper g) (hr : D.RouteAngle G α g θ δ) (s t : ℝ) :
    D.total + t • D.rotate G (bundle α g 0) δ s =
      full (D.assemble g t) U (D.twist (s • θ)) (D.twist (s • θ)) -
        (U/2) • bias Z - D.offset • 1 := by
  let A := D.twist (s • θ)
  let F := D.assemble g t
  have he : full F U A A - (U/2) • bias Z =
      U • ∑ z : Z, siteOp z - (lead F A + (lead F A)ᴴ) := by
    rw [full,lead_eq (D.proper hg t),conjTranspose_sub,conjTranspose_conjTranspose]
    unfold siteOp
    rw [← onsite_eq]
    abel
  rw [he,D.strong_sum,D.rotate_lead hr,D.lead_weak,conjTranspose_add,conjTranspose_smul,
    star_trivial,smul_neg,smul_add]
  abel

end Layout


end Embed

end Exciton
