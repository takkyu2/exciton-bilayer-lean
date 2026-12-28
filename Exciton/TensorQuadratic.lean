module

public import Exciton.TensorLocal

/-! Uniqueness of the quadratic solution of the scalar two-site Casimir recurrence, including the top boundary. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Magnet

open scoped ComplexOrder

def weightedStep (a b : ℕ) (F : ℕ → ℂ) (m : ℕ) :=
  ((m:ℂ)+1-b)*((a:ℂ)-m)*(F m - F (m+1))

theorem quadratic_law {a b : ℕ} {F : ℕ → ℂ} {Z : ℂ} (hs : b+1 < a)
    (he : ∀ m, b ≤ m → m < a →
      weightedStep a b F (m+1) - weightedStep a b F m = 6*F (m+1) - 2*Z)
    {m : ℕ} (hl : b ≤ m) (hr : m ≤ a) :
    F m = F a + 2*((a:ℂ)-m)*((m:ℂ)-b)*(Z-3*F a) / (((a:ℂ)-b)*(a-b-1)) := by
  let D := ((a:ℂ)-b)*(a-b-1)
  let G (k : ℕ) := F a + 2*((a:ℂ)-k)*((k:ℂ)-b)*(Z-3*F a) / D
  have hd : D ≠ 0 := by
    have h₁ : (b:ℂ) < a := by exact_mod_cast (show b < a by omega)
    have h₂ : (b:ℂ)+1 < a := by exact_mod_cast hs
    exact mul_ne_zero (sub_ne_zero.mpr h₁.ne') (sub_ne_zero.mpr ((lt_sub_iff_add_lt'.mpr h₂).ne'))
  have hg (m : ℕ) : weightedStep a b G (m+1) - weightedStep a b G m =
      6*G (m+1) - 2*Z := by
    unfold weightedStep G
    push_cast
    field_simp
    unfold D
    ring
  suffices F m = G m ∧ weightedStep a b F m = weightedStep a b G m from this.1
  induction hr using Nat.decreasingInduction with
  | self => simp [G,weightedStep]
  | of_succ m hm ih =>
    have hh := he m hl hm
    obtain ⟨h₁,h₂⟩ := ih (by omega)
    rw [h₁,h₂] at hh
    have h₃ := sub_right_inj.mp (hh.trans (hg m).symm)
    refine ⟨?_,h₃⟩
    unfold weightedStep at h₃
    have hm' : (b:ℂ) < (m:ℂ)+1 := by exact_mod_cast (show b < m+1 by omega)
    have he' : (m:ℂ) < a := by exact_mod_cast hm
    rw [h₁] at h₃
    exact sub_left_inj.mp (mul_left_cancel₀
      (mul_ne_zero (sub_ne_zero.mpr hm'.ne') (sub_ne_zero.mpr he'.ne')) h₃)

end Magnet

end Exciton
