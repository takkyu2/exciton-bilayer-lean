module

public import Exciton.SameBox

/-! The physical adjacent-sector energy difference at a plateau and inside a movable band. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Tile

open Torus Torus.Plateau Cold
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {p q : ℕ} [NeZero q] {U h : ℝ}

def pairJump {X E : Type} [DecidableEq X] [Fintype X] [Fintype E] (g : Net X E)
    (m : ℕ) (U : ℝ) :=
  groundEnergy g (m+1) U 0 0 + groundEnergy g (m-1) U 0 0 - 2*groundEnergy g m U 0 0

theorem plateau_jump (a : ι) (hp : 0 < p) (hpq : p < q) (ha : 2*p ≠ q)
    (hn : ∀ i, 3 ≤ N i) (hi : Fintype.card ι ≤ 3)
    (hh : |h| ≤ scale) (hu : |U| ≤ scale) :
    98/25 ≤ pairJump (array a p q N h) (filling p N) U := by
  have hm : 0 < filling p N :=
    Nat.mul_pos (Nat.mul_pos (by decide) hp) (prod_pos fun _ _ => NeZero.pos _)
  have ht := filling_lt a hpq N
  have h₁ := transfer_plateau a hpq ha hn hi hh hu (Nat.succ_le_of_lt ht)
  have h₂ := transfer_plateau a hpq ha hn hi hh hu ((Nat.sub_le (filling p N) 1).trans ht.le)
  have he : ((filling p N + 1 : ℕ):ℝ) - filling p N = 1 := by push_cast; ring
  have he' : ((filling p N - 1 : ℕ):ℝ) - filling p N = -1 := by
    rw [Nat.cast_sub hm,Nat.cast_one]; ring
  rw [he,abs_one] at h₁
  rw [he',abs_neg,abs_one] at h₂
  unfold pairJump
  linarith only [h₁,h₂]

theorem narrow {C : ℝ} (hc : 0 < C) (hh : 0 < h)
    (he : h ≤ 1/(1+2*C)) : 2*C*h^2 < 1 := by
  rw [le_div_iff₀ (by positivity)] at he
  have h₁ : h ≤ 1 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right (show h^2 ≤ h by nlinarith) hc.le]

theorem adjacent {X E : Type} [DecidableEq X] [Fintype X] [Fintype E]
    {g : Net X E} {m : ℕ} {C : ℝ} (hm : 0 < m)
    (h₁ : |groundEnergy g m U 0 0 - groundEnergy g (m+1) U 0 0| ≤
      C*h^2*|((m+1:ℕ):ℝ)-m|)
    (h₂ : |groundEnergy g m U 0 0 - groundEnergy g (m-1) U 0 0| ≤
      C*h^2*|((m-1:ℕ):ℝ)-m|) :
    |pairJump g m U| ≤ 2*C*h^2 := by
  rw [Nat.cast_add,Nat.cast_one,add_sub_cancel_left,abs_one, mul_one] at h₁
  rw [Nat.cast_sub hm,Nat.cast_one,sub_right_comm (m:ℝ),sub_self,zero_sub,abs_neg,abs_one,mul_one] at h₂
  unfold pairJump
  rcases abs_le.mp h₁ with ⟨l,r⟩
  rcases abs_le.mp h₂ with ⟨i,j⟩
  rw [abs_le]
  constructor <;> linarith


end Tile

end Exciton
