module

public import Exciton.MoveEnd

/-! Transport past a shared vertex. The estimate is for unordered pairs, so the two paths may intersect. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Spread

variable {X E : Type} {g : Net X E} {x y u v z : X} {j k : ℕ}

inductive Walk (g : Net X E) : ℕ → X → X → Prop
  | stay (k : ℕ) (x : X) : Walk g k x x
  | step {k : ℕ} {x z u : X} : nextTo g x z → Walk g k z u → Walk g (k+1) x u

theorem nextTo.rev (h : nextTo g x y) : nextTo g y x := by
  obtain ⟨e,h⟩ := h
  exact ⟨e,h.elim (fun t => Or.inr t.symm) (fun t => Or.inl t.symm)⟩

theorem Walk.mono (h : Walk g j x y) (hjk : j ≤ k) : Walk g k x y := by
  induction h generalizing k with
  | stay => exact .stay ..
  | step he _ ih =>
    cases k
    · omega
    exact .step he (ih (by omega))

theorem Walk.join (h : Walk g j x y) (t : Walk g k y u) : Walk g (j+k) x u := by
  induction h with
  | stay => exact t.mono (by omega)
  | step he _ ih =>
    rw [Nat.succ_add]
    exact .step he (ih t)

theorem Walk.rev (h : Walk g k x y) : Walk g k y x := by
  induction h with
  | stay => exact .stay ..
  | step he _ ih => exact ih.join (.step he.rev (.stay 0 _))

structure Transport (g : Net X E) (p : X → X → ℝ) : Prop where
  distinct : ∀ {x v}, nextTo g x v → x ≠ v
  range : ∀ x y, p x y ∈ Set.Icc (0:ℝ) 1
  symm : ∀ x y, p x y = p y x
  step : ∀ {x y v}, nextTo g x v → v ≠ y → (p v y)^16 ≤ p x y

variable {p : X → X → ℝ}

theorem Transport.bind (h : Transport g p)
    (ha : (p u y)^(16^k) ≤ p z y) (hb : (p z y)^16 ≤ p x y) :
    (p u y)^(16^(k+1)) ≤ p x y := by
  rw [pow_succ,pow_mul]
  exact (pow_le_pow_left₀ (pow_nonneg (h.range u y).1 _) ha 16).trans hb

theorem Transport.trim (h : Transport g p) (hj : j ≤ k) :
    (p u y)^(16^k) ≤ (p u y)^(16^j) :=
  pow_le_pow_of_le_one (h.range _ _).1 (h.range _ _).2
    (Nat.pow_le_pow_right (by decide) hj)

theorem Transport.along (h : Transport g p) (hu : u ≠ y) (t : Walk g k x u) :
    (p u y)^(16^k) ≤ p x y := by
  induction k using Nat.strong_induction_on generalizing x y with
  | ind k ih =>
    cases t with
    | stay => exact pow_le_of_le_one (h.range _ _).1 (h.range _ _).2 (by positivity)
    | @step a _ z _ he t =>
      by_cases hy : z = y
      · subst z
        cases t with
        | stay => exact (hu rfl).elim
        | @step b _ w _ hw t =>
          have hi := ih b (by omega) hu t
          by_cases hx : w = x
          · subst w
            exact (h.trim (by omega : b ≤ b+1+1)).trans hi
          have hj : (p w y)^16 ≤ p w x := by
            rw [h.symm w y,h.symm w x]
            exact h.step he (h.distinct hw)
          have hk : (p w x)^16 ≤ p x y := by
            rw [h.symm x y]
            exact h.step hw hx
          rw [pow_succ,pow_succ,pow_mul,pow_mul]
          exact (pow_le_pow_left₀ (by have := (h.range u y).1; positivity)
            ((pow_le_pow_left₀ (pow_nonneg (h.range _ _).1 _) hi 16).trans hj) 16).trans hk
      exact h.bind (ih a (by omega) hu t) (h.step he hy)

theorem Transport.pair (h : Transport g p) (ht : u ≠ v)
    (a : Walk g j x u) (b : Walk g k y v) :
    (p u v)^(16^(j+k)) ≤ p x y := by
  by_cases hy : u = y
  · subst u
    by_cases hx : v = x
    · subst v
      rw [h.symm x y]
      exact pow_le_of_le_one (h.range _ _).1 (h.range _ _).2 (by positivity)
    rw [pow_add,pow_mul]
    have hh := h.along ht a
    have hi := h.along hx b
    rw [h.symm v x,h.symm y x] at hi
    exact (pow_le_pow_left₀ (pow_nonneg (h.range _ _).1 _) hh _).trans hi
  rw [add_comm,pow_add,pow_mul]
  have hh := h.along ht.symm b
  rw [h.symm v u,h.symm y u] at hh
  exact (pow_le_pow_left₀ (pow_nonneg (h.range _ _).1 _) hh _).trans (h.along hy a)


end Spread

end Exciton
