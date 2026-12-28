module

public import Exciton.BorealBox

/-! The anisotropic Laplacian, summation by parts and the localized energy identity. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas
set_option backward.isDefEq.respectTransparency false

open Torus Glaze
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s h m n : ℕ} {A : ι → ℝ} {u v : Point N → ℝ}


def fd (u : Point N → ℝ) (i : ι) (x : Point N) := u (x+Torus.unit N i)-u x

def bd (u : Point N → ℝ) (i : ι) (x : Point N) := u (x-Torus.unit N i)-u x

def lap (A : ι → ℝ) (u : Point N → ℝ) (x : Point N) :=
  ∑ i, A i ^ 2 * bd (fd u i) i x

def Harm (A : ι → ℝ) (o : Point N) (r : ℕ) (u : Point N → ℝ) :=
  ∀ x, distance o x < r → lap A u x = 0

def energy (A : ι → ℝ) (u : Point N → ℝ) := ∑ i, A i ^ 2 * ∑ x, fd u i x ^ 2

theorem adj (i : ι) (u v : Point N → ℝ) :
    ∑ x, fd u i x * v x = ∑ x, u x * bd v i x := by
  simp only [fd,bd,sub_mul,mul_sub,sum_sub_distrib]
  congr 1
  exact sum_shift (Torus.unit N i) _ _ fun x => by simp only [add_sub_cancel_right]

theorem green (A : ι → ℝ) (u v : Point N → ℝ) :
    ∑ i, A i ^ 2 * ∑ x, fd u i x * fd v i x = ∑ x, u x * lap A v x := by
  simp only [lap,adj,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm ..

theorem Harm.local_energy (q : Harm A o r u) {w : Point N → ℝ}
    (hw : ∀ x, r ≤ distance o x → w x = 0) :
    energy A (fun x => w x * u x) =
      ∑ i, A i ^ 2 * ∑ x, (fd w i x)^2 * u x * u (x+Torus.unit N i) := by
  let v (x : Point N) := (w x)^2 * u x
  have hz : ∑ x, v x * lap A u x = 0 := by
    apply sum_eq_zero
    intro x _
    rcases lt_or_ge (distance o x) r with hx|hx
    · rw [q x hx,mul_zero]
    simp [v,hw x hx]
  rw [← green] at hz
  rw [← zero_add (∑ i, _),← hz,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by
    rw [← mul_add,← sum_add_distrib]
    exact congrArg (A i ^ 2 * ·) (sum_congr rfl fun x _ => by simp only [fd,v]; ring)

end Exciton.Boreas
