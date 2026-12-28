module

public import Exciton.CragBatch
public import Exciton.CragToll

/-! Allocate each finite input to precisely one generation. -/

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

variable {I : Type} [Fintype I] {c : I → Point N} {π₀ : Point N → Point N}
    {Y₀ : Set (Point N)} {j₀ i₀ : I}

open Real
variable {c₀ : Point N} {f : Point N → ℝ} {G : ℕ → Finset (Point N)}

variable [DecidableEq I] {T₀ : Type} {V : I → T₀ → Wind N}
    {F₀ : I → ℕ → Finset (Point N)} {u₀ : I → Point N → ℝ}

variable {Z₁ Z₂ : Set (Point N × ℕ)} {t₀ : List (Wind N)}

variable {d₀ : I → ℕ} {k₀ : ℕ} {f₀ : I → T₀ → ℝ}


def prior (d : I → ℕ) (k : ℕ) : Finset I := univ.filter fun i => d i < k
def batch (d : I → ℕ) (k : ℕ) : Finset I := univ.filter fun i => d i = k

omit [DecidableEq I] in
theorem prior_iff : i₀ ∈ prior d₀ k₀ ↔ d₀ i₀ < k₀ := by simp [prior]

omit [DecidableEq I] in
theorem batch_iff : i₀ ∈ batch d₀ k₀ ↔ d₀ i₀ = k₀ := by simp [batch]

theorem prior_succ (d₀ : I → ℕ) (k : ℕ) : prior d₀ (k+1) = prior d₀ k ∪ batch d₀ k := by
  ext i
  rw [mem_union,prior_iff,prior_iff,batch_iff]
  omega

omit [DecidableEq I] in
theorem prior_start (d₀ : I → ℕ) : prior d₀ 0 = ∅ := by ext; simp [prior]

omit [DecidableEq I] in
theorem prior_apart (d₀ : I → ℕ) (k : ℕ) : Disjoint (prior d₀ k) (batch d₀ k) :=
  disjoint_left.mpr fun _ h h' => (prior_iff.mp h).ne (batch_iff.mp h')

omit [DecidableEq I] in
theorem prior_done (d₀ : I → ℕ) : ∃ k, prior d₀ k = univ := by
  refine ⟨univ.sup d₀ + 1,eq_univ_of_forall fun i =>
    prior_iff.mpr (Nat.lt_succ_of_le (le_sup (f:=d₀) (mem_univ i)))⟩

def sites (c : I → Point N) (d₀ : I → ℕ) (k : ℕ) : batch d₀ k → Point N :=
  fun i => c i.val

def pending (c : I → Point N) (d₀ : I → ℕ) (k : ℕ) : Set (Point N) :=
  {y | ∃ i, k ≤ d₀ i ∧ y = c i}

structure Seen (c : I → Point N) (d₀ : I → ℕ) (k : ℕ) (S : Finset (Point N))
    (Z₁ : Set (Point N × ℕ)) : Prop where
  centers : ∀ x m, (x,m) ∈ Z₁ → ∃ i, d₀ i < k ∧ x = c i ∧ m = clock (d₀ i)
  cover : ∀ x ∈ S, ∃ i, d₀ i < k ∧ distance (c i) x ≤ rad (clock (d₀ i))

structure Waves (A : ι → ℝ) (a : ι) (c : I → Point N) (d₀ : I → ℕ)
    (V : I → T₀ → Wind N) : Prop where
  coef : Coeff A
  side : ∀ i, rad (clock (d₀ i)) ≤ N a
  apart : ∀ i j, i ≠ j → d₀ i ≤ d₀ j → gap (clock (d₀ i)) ≤ distance (c i) (c j)
  light : ∀ i s t, Light (c i) (clock (d₀ i)) (limit (d₀ i)) (V i s - V i t)
  closed : ∀ i j, d₀ i < d₀ j → ∀ t, V j t ∈ zone A (ball (c i) (rad (clock (d₀ i))))

end Exciton.Boreas
