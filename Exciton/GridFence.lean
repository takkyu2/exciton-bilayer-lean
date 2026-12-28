module

public import Exciton.GridStride

/-! Clearance of the rectangular patches from the vertical posts, leaves and outer boundary. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Atlas

open Grove Grove.Fan
variable {d : Bool} {s r : ℕ} [NeZero s] [NeZero r] {i j : ℕ} {b u : Bool}

variable {a a' : Arm d} {k k' : Fin (len s r)} {j₀ j₁ : Fin (2*r)}
  {p q : Spot} {t v : ℤ} {x y : Wood d s r}

variable {l l' : ℤ}

theorem stride_hub (s r : ℕ) : hub s r = stride s (2*r) := by
  unfold hub len stride
  push_cast
  ring

theorem stride_reach (s r : ℕ) : reach s r = stride s (4*r) := by
  rw [reach,stride_hub]
  unfold stride
  ring

omit [NeZero s] in
theorem opposite (ht : inner s t) : inner s (-t+1) := by
  obtain ⟨l,h₁,h₂⟩ := ht
  refine ⟨-l-1,?_⟩
  have he : stride s (-l-1) = -stride s (l+1) := by unfold stride; ring
  have hd : stride s (-l-1+1) = -stride s l := by unfold stride; ring
  rw [window,he,hd]
  omega

omit [NeZero s] in
theorem far_axis (ht : inner s t) : 8 ≤ |t| := by
  have he := spacing ht 0
  simp [stride] at he
  rw [abs_eq_max_neg]
  omega

omit [NeZero s] in
theorem gap_axis (ht : inner s t) (l : ℤ) :
    |t| ≤ stride s l - 8 ∨ stride s l + 8 ≤ |t| := by
  have h₁ := spacing ht l
  have h₂ := spacing ht (-l)
  rw [show stride s (-l) = -stride s l by unfold stride; ring] at h₂
  rw [abs_eq_max_neg]
  omega

omit [NeZero s] in
theorem far_hub (ht : inner s t) (r : ℕ) :
    |t| ≤ hub s r - 8 ∨ hub s r + 8 ≤ |t| := by
  rw [stride_hub]
  exact gap_axis ht _

omit [NeZero r] [NeZero s] in
theorem far_end (ht : inner s t) (he : |t| ≤ reach s r) : |t| ≤ reach s r - 8 := by
  rw [stride_reach] at he ⊢
  have := gap_axis ht (4*r)
  omega

omit [NeZero r] [NeZero s] in
theorem far_notch (ht : inner s t) (hn : notch s r v) :
    |t| ≤ v - 7 ∨ v + 9 ≤ |t| := by
  obtain ⟨l,rfl⟩ := hn
  have he : mark s l.val = stride s (2*l.val+1) - 1 := by
    unfold mark start stride
    push_cast
    ring
  rw [he]
  have := gap_axis ht (2*l.val+1)
  omega

def live (d : Bool) (s : ℕ) (p : Spot) :=
  inner s p.x ∧ inner s p.y ∧ (d = true → inner s p.z)

end Atlas

end Exciton
