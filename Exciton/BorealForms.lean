module

public import Exciton.BorealField

/-! The physical gradient and divergence and the local curl constraint. -/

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


def mainCol (p : Wind N) (i : ι) := col p (Sum.inl i)

def grad (A : ι → ℝ) (u : Point N → ℝ) : Wind N :=
  pack fun x => Sum.elim (fun i => A i * fd u i x) (fun _ => 0)

def divg (A : ι → ℝ) (p : Wind N) (x : Point N) :=
  ∑ i, A i * bd (mainCol p i) i x

def ClosedAt (A : ι → ℝ) (p : Wind N) (x : Point N) :=
  (∀ i j, A i * fd (mainCol p j) i x = A j * fd (mainCol p i) j x) ∧
  ∀ (k : ι ⊕ Bool) i, fd (col p (Sum.inr k)) i x = 0

omit [Fintype ι] [∀ i, NeZero (N i)] in
theorem main_grad (A : ι → ℝ) (u : Point N → ℝ) (i : ι) (x : Point N) :
    mainCol (grad A u) i x = A i * fd u i x := rfl

omit [Fintype ι] [∀ i, NeZero (N i)] in
theorem aux_grad (A : ι → ℝ) (u : Point N → ℝ) (k : ι ⊕ Bool) (x : Point N) :
    col (grad A u) (Sum.inr k) x = 0 := rfl

theorem grad_dot (A : ι → ℝ) (u : Point N → ℝ) (p : Wind N) :
    dot (grad A u) p = ∑ x, u x * divg A p x := by
  rw [wind_dot]
  have he (x : Point N) : ∑ k, col (grad A u) k x * col p k x =
      ∑ i, A i * (fd u i x * mainCol p i x) := by
    rw [Fintype.sum_sum_type]
    simp only [aux_grad,zero_mul,sum_const_zero,add_zero]
    exact sum_congr rfl fun i _ => mul_assoc ..
  simp only [he,divg,mul_sum]
  rw [sum_comm,sum_comm (s:=univ) (t:=univ) (f:=fun x i => u x * (A i * bd (mainCol p i) i x))]
  exact sum_congr rfl fun i _ => by
    rw [← mul_sum,adj,mul_sum]
    exact sum_congr rfl fun x _ => mul_left_comm ..

omit [Fintype ι] [∀ i, NeZero (N i)] in
theorem grad_closed (A : ι → ℝ) (u : Point N → ℝ) (x : Point N) : ClosedAt A (grad A u) x := by
  constructor
  · intro i j
    simp only [fd,main_grad,add_right_comm x (Torus.unit N i) (Torus.unit N j)]
    ring
  exact fun k i => sub_self 0

end Exciton.Boreas
