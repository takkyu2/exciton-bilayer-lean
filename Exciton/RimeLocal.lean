module

public import Exciton.RimeCross
public import Exciton.RimeChange

/-! Weighted local input and dual measurements for well separated translates. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Glaze
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W B C L M : E →ₗ[ℝ] E} {A F : E → E} {z x y : E} {d c u v : ℝ}

open MeasureTheory Filter Topology
variable {f : E → ℝ} {g : E → E} {H : E → E →ₗ[ℝ] E} {a w : E}
    {s t K D : ℝ} {p : ℝ → ℝ}

open Bath Function
variable {I T : Type} [Fintype I] [DecidableEq I] [Fintype T] [Nonempty T]
    {R : I → I → ℝ} {b b' : I → ℝ} {ρ : (I → T) → ℝ} {q : (I → T) → E}
    {U : (I → T) → E → ℝ} {G : (I → T) → E → E}

variable {V : I → T → E} {k : I → T → ℝ}

variable {P Q : I → E →ₗ[ℝ] E} {α β γ : ℝ}


structure Localized (P Q : I → E →ₗ[ℝ] E) (V : I → T → E) (H : E → E →ₗ[ℝ] E)
    (α : ℝ) : Prop where
  dual : ∀ i x y, dot (Q i x) (P i y) = dot x y
  small : ∀ i a b, ‖P i (V i a - V i b)‖ ≤ α
  mild : ∀ i x y, ‖P i (H x y)‖ ≤ ‖P i y‖

def Overlap (Q : I → E →ₗ[ℝ] E) (L W : E →ₗ[ℝ] E) (b : I → ℝ) (β : ℝ) :=
  ∀ y, Bath.energy b (fun i => ‖Q i (L y)‖) ≤ (β * ‖W y‖)^2

def Apart (Q : I → E →ₗ[ℝ] E) (V : I → T → E) (α : ℝ) (R : I → I → ℝ) :=
  ∀ i j, i ≠ j → ∀ a b, 4 * α * ‖Q j (V i a - V i b)‖ ≤ R j i

omit [Fintype I] [DecidableEq I] [Fintype T] [Nonempty T] in
theorem Localized.one (h : Localized P Q V H α) (i : I) (a b : T) (x y : E) :
    |dot y ((V i a-V i b) + H x (V i a-V i b))| ≤ ‖Q i y‖ * (2*α) := by
  rw [← h.dual i,map_add (P i)]
  refine (dot_abs ..).trans (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_)
    (norm_nonneg _))
  linarith only [h.mild i x (V i a - V i b),h.small i a b]

omit [Fintype I] [DecidableEq I] [Fintype T] [Nonempty T] in
theorem Localized.mixed (h : Localized P Q V H α) (ha : Apart Q V α R) : MixedBound V H R := by
  intro i j hij a b c d x
  exact (h.one j c d x _).trans (by linarith only [ha i j hij a b])

omit [DecidableEq I] [Fintype T] [Nonempty T] in
theorem Localized.test (h : Localized P Q V H α) (ho : Overlap Q L W b β) :
    MeasureBound W L b V H (2*α*β) := by
  intro y a c z
  have hk := mul_le_mul_of_nonneg_right (ho y) (sq_nonneg (2*α))
  unfold Bath.energy at *
  rw [sum_mul] at hk
  refine (sum_le_sum (fun i _ => ?_)).trans (hk.trans (le_of_eq (by ring)))
  dsimp only
  rw [mul_pow,mul_pow (b i),mul_assoc (b i ^ 2),← mul_pow (‖_‖ : ℝ),← sq_abs (dot _ _)]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  exact pow_le_pow_left₀ (abs_nonneg _)
    (h.one i (a i) (c i) (z i) (L y)) 2


end Exciton.Glaze
