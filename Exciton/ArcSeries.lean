module

public import Exciton.ArcMode
public import Exciton.ScreenMeter

/-! Integrating the full Fock trace with half-integer local moments requires imposing charge difference first. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Embed.Layout

open Embed Cold Weak Virtual Magnet Circuit Thermal Ribbon Expansion
open scoped ComplexOrder ComplexConjugate MatrixOrder
variable {T ι Z R : Type} [Fintype T] [Fintype ι] [Fintype Z] [Fintype R]
    [DecidableEq T] [DecidableEq ι] [DecidableEq Z] {d : ℕ} {U γ b t β x ε C ρ : ℝ}
    {G : Links T ι} {g : Net Z R} {α : R → ι} {θ : R → ℝ} {δ ϕ : ι → ℝ}
    {V : ι → Mat (Fock Z)} {s r : Finset T} {F I J B : Finset ι}
    {M N : Mat (Fock Z)} {R₀ : ℝ}
variable (D : Layout T Z U)
open Defect Coupled
variable {m n l : ℕ} {ξ z : ℂ}

open Glide
variable {W : ℝ}

def taggedTrace (m : ℕ) (A : Mat (Fock Z)) (z ψ : ℂ) :=
  ∑ i : Fock Z, A i i * monomial m z ψ i.1.card i.2.card

theorem tagged_eq (M N : Mat (Fock Z)) (m : ℕ) (z ψ : ℂ) :
    (M * tagged Z m z ψ * N).trace = taggedTrace m (N*M) z ψ := by
  rw [Matrix.trace_mul_comm _ N,← Matrix.mul_assoc,tag_entries,taggedTrace,Matrix.trace]
  simp only [diag_apply,mul_diagonal]

omit [DecidableEq Z] in
theorem tag_diff (A : Mat (Fock Z)) (m : ℕ) (z ψ : ℂ) (W : ℝ) :
    Differentiable ℂ (fun t => taggedTrace m A (z+t/W) ψ) := by
  unfold taggedTrace monomial
  fun_prop

theorem balanced_arc (hn : Fintype.card Z < n) (hW : 1 ≤ W) (A : Mat (Fock Z)) (m : ℕ) (z : ℂ) :
    averageArc (fun j : Fin n => fun t => taggedTrace m A (z+t/W) (mesh n j)) W =
      ((n:ℂ)*breadth W)*(A * sectionAt Z m m).trace := by
  rw [averageArc,← arc_sum _ (fun j => (tag_diff A m z (mesh n j) W).continuous)]
  let f (i : Fock Z) (t : ℂ) := A i i *
    (if i.1.card=i.2.card then (n:ℂ)*Complex.exp ((z+t/W)*((i.1.card:ℂ)-m)) else 0)
  have he : (fun t : ℂ => ∑ j : Fin n, taggedTrace m A (z+t/W) (mesh n j)) =
      fun t => ∑ i, f i t := by
    funext t
    unfold taggedTrace
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_sum,imbalance_sum ((card_le_univ _).trans_lt hn) ((card_le_univ _).trans_lt hn)]
  have hc (i : Fock Z) : Continuous (f i) := by
    unfold f
    split <;> fun_prop
  rw [he,arc_sum _ hc,sectionAt,Matrix.trace,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [diag_apply,mul_diagonal]
  unfold f counts
  by_cases h : i.1.card = i.2.card
  · simp only [h,ite_true,arc_scale,arc_mode hW]
    by_cases hh : i.2.card = m <;> simp [hh]
    ring
  have ha : (i.1.card,i.2.card) ≠ (m,m) := fun e => h ((Prod.mk.inj e).1.trans (Prod.mk.inj e).2.symm)
  simp [ha,h,Glide.arc]

end Embed.Layout

end Exciton
