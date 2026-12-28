module

public import Exciton.ContactPairs

/-! Sum all microscopic bonds of a component pair, with arbitrary counterflow phases. -/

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

def singleLink (x y : Z) (c : ℂ) := -(c • bondOp x y + (c • bondOp x y)ᴴ)

def link (g : Net Z R) (θ : R → ℝ) (r : R) :=
  singleLink (g.dst r) (g.src r) (weight (g.amp r) (θ r))

def bundle (α : R → ι) (g : Net Z R) (θ : R → ℝ) (i : ι) :=
  ∑ r with α r = i, link g θ r

def Bound (α : R → ι) (g : Net Z R) (b : ℝ) :=
  ∀ i, 4 * (∑ r with α r = i, |g.amp r|) ≤ b

omit [Fintype R] in
theorem link_adj (g : Net Z R) (θ : R → ℝ) (r : R) : (link g θ r).IsHermitian := by
  rw [IsHermitian,link,singleLink,conjTranspose_neg,conjTranspose_add,
    conjTranspose_conjTranspose,add_comm]

omit [Fintype R] in
theorem link_norm (g : Net Z R) (θ : R → ℝ) (r : R) : ‖link g θ r‖ ≤ 4 * |g.amp r| := by
  have hw (t a : ℝ) : ‖weight t a‖ = |t| := by
    simp [weight,Complex.norm_exp]
  rw [link,singleLink,norm_neg]
  refine (norm_add_le ..).trans ?_
  rw [← star_eq_conjTranspose,norm_star,norm_smul,hw]
  nlinarith [mul_le_mul_of_nonneg_left (bond_bound (g.dst r) (g.src r)) (abs_nonneg (g.amp r))]

omit [Fintype ι] in
theorem bundle_adj (α : R → ι) (g : Net Z R) (θ : R → ℝ) (i : ι) :
    (bundle α g θ i).IsHermitian := by
  rw [IsHermitian,bundle,conjTranspose_sum]
  exact sum_congr rfl fun r _ => (link_adj g θ r).eq

omit [Fintype ι] in
theorem bundle_norm (hb : Bound α g b) (θ : R → ℝ) (i : ι) : ‖bundle α g θ i‖ ≤ b := by
  refine (norm_sum_le ..).trans ((sum_le_sum fun r _ => link_norm g θ r).trans ?_)
  rw [← Finset.mul_sum]
  exact hb i

theorem bundle_sum (α : R → ι) (g : Net Z R) (θ : R → ℝ) :
    ∑ i, bundle α g θ i = -(motion g θ + (motion g θ)ᴴ) := by
  rw [show ∑ i, bundle α g θ i = ∑ r, link g θ r from sum_fiberwise _ _ _]
  simp only [link,singleLink,sum_neg_distrib,sum_add_distrib,motion,bondOp,conjTranspose_sum]


end Embed

end Exciton
