module

public import Exciton.PartsCorner

/-! The many-contact partition comparison in every common conserved sector at once. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Circuit

open Weak Virtual
open scoped ComplexOrder ComplexConjugate
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {A B C D P Q S : Mat I} {W : Matrix I J ℂ} {a b c d t : ℝ}
variable {E : Type} [Fintype E] {R V F : E → Mat I}
variable {N : E → Finset E} {Δ : ℕ} {T : Finset E} {e : E}
open scoped MatrixOrder
variable {P₀ H₀ : E → Mat I} {γ : ℝ}

namespace Parts
variable (h : Parts A H₀ P₀ V N Δ γ b)
include h

theorem thermal [DecidableEq E] (hs : Wᴴ * W = 1)
    (ha : Commute A (W*Wᴴ)) (hp : ∀ i, Commute (H₀ i) (W*Wᴴ))
    (hv : ∀ i, Commute (V i) (W*Wᴴ)) (hj : ∀ i, (V i).IsHermitian)
    (hd : ∑ i, H₀ i ≤ d • A) (ht : |t| ≤ 1) (hr : 2*(2*b/γ)*Δ*|t| ≤ 1/2)
    {β : ℝ} (he : 0 ≤ β) :
    let Z := sumHeat β (corner W (A+t • ∑ e, V e))
    let Z' (x : ℝ) := sumHeat β (corner W (x • A + t^2 • ∑ e, h.effective e))
    let r := β * (Fintype.card E * remainder b γ Δ t)
    let η := fraction b γ d Δ t
    Real.exp (-r) * Z' (1+η) ≤ Z ∧ Z ≤ Real.exp r * Z' (1-η) := by
  have hh : (∑ i, h.effective i).IsHermitian := by
    rw [IsHermitian,conjTranspose_sum]
    exact sum_congr rfl fun i _ => (h.effective_adj hj i).eq
  have hu := (h.projected hs hd ht hr).thermal (corner_adj (h.converted_adj hj _) _)
    (corner_adj (h.adj.add (hh.smul (by simp [IsSelfAdjoint]))) _)
    (corner_adj (h.adj.smul (by simp [IsSelfAdjoint])) _) he
  have hx (x : ℝ) :
      corner W (A+t^2 • ∑ i, h.effective i) + corner W (x • A) =
      corner W ((1+x) • A + t^2 • ∑ i, h.effective i) := by
    simp only [corner,add_smul,one_smul,Matrix.mul_add,Matrix.add_mul]
    abel
  have hy (x : ℝ) :
      corner W (A+t^2 • ∑ i, h.effective i) - corner W (x • A) =
      corner W ((1-x) • A + t^2 • ∑ i, h.effective i) := by
    simp only [corner,sub_smul,one_smul,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_add,
      Matrix.add_mul]
    abel
  rw [hx,hy] at hu
  unfold sumHeat at hu
  rw [h.preserve hs ha hp hv] at hu
  exact hu

end Parts


end Circuit

end Exciton
