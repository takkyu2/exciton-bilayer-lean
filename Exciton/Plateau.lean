module

public import Exciton.Pattern

/-! The nearest-neighbour dimer array for a prescribed rational filling. Its weak-bond regime is treated directly in the canonical sector. -/

@[expose] public section
noncomputable section
open Finset Matrix
open scoped ComplexConjugate Kronecker
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Torus
open Weak

namespace Plateau
variable {ι : Type} [DecidableEq ι] {p q : ℕ} {h t : ℝ}

def period (a : ι) (q : ℕ) (i : ι) := if i = a then 2*q else 1
instance period_ne (a : ι) (q : ℕ) [NeZero q] (i : ι) : NeZero (period a q i) := by
  unfold period
  split <;> infer_instance

@[simp] theorem period_axis (a : ι) (q : ℕ) : period a q a = 2*q := by simp [period]
theorem period_prod [Fintype ι] (a : ι) (q : ℕ) : (∏ i, period a q i) = 2*q := by
  rw [prod_eq_single a]
  · exact period_axis a q
  · intro j _ hj
    simp [period,hj]
  simp

def count (p q : ℕ) := 2 * min p (q-p)
def strong (a : ι) (p q : ℕ) (e : Edge (period a q)) : Prop :=
  e.2 = a ∧ (e.1 a).val < 2 * count p q ∧ (e.1 a).val % 2 = 0

open Classical in
def pattern (a : ι) (p q : ℕ) (t h : ℝ) (e : Edge (period a q)) : ℝ :=
  if strong a p q e then t else h

theorem count_pos (hp : 0 < p) (hpq : p < q) : 0 < count p q := by
  unfold count
  omega

theorem count_lt [NeZero q] (ha : 2*p ≠ q) : count p q < q := by
  have := NeZero.pos q
  unfold count
  omega

theorem both (a : ι) [Nontrivial ι] (hp : 0 < p) (hpq : p < q) (hh : 0 < h) (ht : h < t) :
    TwoValues (pattern a p q t h) t h := by
  refine ⟨hh,ht,Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨e,rfl⟩
    unfold pattern
    split <;> simp
  intro x hx
  rcases (show x = t ∨ x = h from hx) with rfl|rfl
  · exact ⟨(0,a),by simp [pattern,strong,count_pos hp hpq]⟩
  obtain ⟨j,hj⟩ := exists_ne a
  exact ⟨(0,j),by simp [pattern,strong,hj]⟩

theorem boundary_weak (a : ι) [NeZero q] (ha : 2*p ≠ q) (t h : ℝ) :
    WeakBoundary (pattern a p q t h) h := by
  intro x i he
  apply ite_eq_right
  rintro ⟨h₁,h₂,_⟩
  change i = a at h₁
  subst i
  change (x a).val < 2 * count p q at h₂
  have he' := he.trans (period_axis a q)
  have := count_lt ha
  omega

theorem disjoint_next (a : ι) [NeZero q] {x : Point (period a q)}
    (ha : 2*p ≠ q) (hx : strong a p q (x,a)) :
    ¬strong a p q (tip (x,a),a) := by
  have h₁ : (x a).val < 2 * count p q := hx.2.1
  have h₂ : (x a).val % 2 = 0 := hx.2.2
  have h₃ := count_lt ha
  intro hn
  have hh : (tip (x,a) a).val % 2 = 0 := hn.2.2
  have hp := period_axis a q
  rw [tip_dir,Plane.plus_one_val] at hh
  split at hh <;> omega

variable [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)] [NeZero q]
def filling (p : ℕ) (N : ι → ℕ) := 2*p * ∏ i, N i

theorem filling_eq (a : ι) (p q : ℕ) [NeZero q] (N : ι → ℕ) [∀ i, NeZero (N i)] :
    filling p N * q = Fintype.card (Box (period a q) N) * p := by
  rw [filling,card_box,period_prod]
  ring

theorem filling_lt (a : ι) (hpq : p < q) (N : ι → ℕ) [∀ i, NeZero (N i)] :
    filling p N < Fintype.card (Box (period a q) N) := by
  rw [filling,card_box,period_prod]
  exact Nat.mul_lt_mul_of_pos_right (by omega) (prod_pos fun i _ => NeZero.pos _)

theorem cluster (a : ι) (hpq : p < q) (ha : 2*p ≠ q) (hn : ∀ i, 3 ≤ N i)
    (U t : ℝ) (hh : 0 ≤ h) {β : ℝ} (hb : allowed (period a q) β h)
    (A : Bond (period a q) N → ℝ) (x y : Box (period a q) N) :
    ‖G (grid (repeatCell _ N (pattern a p q t h))) (filling p N) U β A x y‖ ≤
      9 / 2 ^ distance (cell (period a q) N x) (cell (period a q) N y) := by
  apply box_cluster _ (filling_lt a hpq N).le U A ((boundary_weak a ha t h).cross hh) hb
  exact fun i => (hn i).trans (Nat.le_mul_of_pos_left _ (NeZero.pos _))

theorem both_zero (a : ι) (hpq : p < q) (ha : 2*p ≠ q) (K : ℕ) (hh : 0 ≤ h)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (N : ι → ℕ) [∀ i, NeZero (N i)],
    (∀ i, n ≤ N i) → (∀ i, N i ≤ K*n) →
    ∀ t U β : ℝ, 0 < β → allowed (period a q) β h →
    ∀ r s : ι → ℝ, (∀ i, |r i| ≤ 1) → (∀ i, |s i| ≤ 1) →
      |stiffness (repeatCell _ N (pattern a p q t h)) (filling p N) U β r s| < ε := by
  obtain ⟨n₀,h₀⟩ := stiffness_zero (period a q) K hh hε
  refine ⟨max 3 n₀,?_⟩
  intro n hn N _ h₁ h₂ t U β hb hw r s hr hs
  exact h₀ n (le_of_max_le_right hn) N h₁ h₂ (fun i =>
    ((le_of_max_le_left hn).trans (h₁ i)).trans (Nat.le_mul_of_pos_left _ (NeZero.pos _)))
    _ ((boundary_weak a ha t h).cross hh) _ (filling_lt a hpq N).le U β hb hw r s hr hs

end Plateau
end Torus
end Exciton
