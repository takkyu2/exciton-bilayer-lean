module

public import Exciton.RidgeStack
public import Exciton.RidgeDual

/-! Combine the local square weight with a spatial envelope flat on all integrated stars. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas
set_option backward.isDefEq.respectTransparency false

open Torus Glaze
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s h m n : ℕ} {A : ι → ℝ} {u v : Point N → ℝ}

variable {p q w : Wind N} {k : Slot ι} {S T : Finset (Point N)}
    {X Y Z : Wind N →ₗ[ℝ] Wind N} {l b : List (Wind N)}

variable {F : ℕ → Finset (Point N)} {α β γ : ℝ} {a : ι}


def focus (u : Point N → ℝ) (F : ℕ → Finset (Point N)) (n : ℕ) (x : Point N) :=
  Real.sqrt ((u x)^2 + bonus F n x)

def escape (u : Point N → ℝ) (F : ℕ → Finset (Point N)) (n : ℕ) (x : Point N) :=
  (focus u F n x)⁻¹

section
omit [DecidableEq ι] [∀ i, NeZero (N i)]

theorem focus_sq (u : Point N → ℝ) (F : ℕ → Finset (Point N)) (n : ℕ) (x : Point N) :
    (focus u F n x)^2 = (u x)^2 + bonus F n x :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (bonus_nn ..))

theorem focus_pos (hu : ∀ x, 0 < u x) (F : ℕ → Finset (Point N)) (n : ℕ) (x : Point N) :
    0 < focus u F n x := Real.sqrt_pos.mpr
  (add_pos_of_pos_of_nonneg (sq_pos_of_pos (hu x)) (bonus_nn ..))

theorem focus_pair (hu : ∀ x, 0 < u x) (F : ℕ → Finset (Point N)) (n : ℕ) (x : Point N) :
    focus u F n x * escape u F n x = 1 :=
  mul_inv_cancel₀ (focus_pos hu F n x).ne'

end

theorem focus_energy (u : Point N → ℝ) (F : ℕ → Finset (Point N)) (n : ℕ) (p : Wind N) :
    ‖weight (focus u F n) p‖^2 = ‖weight u p‖^2 + extra F n p := by
  rw [norm_weight,norm_weight]
  simp only [focus_sq,add_mul,sum_add_distrib,extra]

theorem under (he : ∀ x ∈ S, u x = 1) (p : Wind N) : part S p ≤ ‖weight u p‖^2 := by
  rw [norm_weight]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ S)
    (fun _ _ _ => mul_nonneg (sq_nonneg _) (size_nn ..)))
  exact sum_le_sum fun x hx => by rw [he _ hx,one_pow,one_mul]

end Exciton.Boreas
