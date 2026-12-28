module

public import Exciton.RidgeBudget
public import Exciton.RidgeApart

/-! The common squared norm bound for the sensitivities of all signs in one layer. -/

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

variable {T₀ : Type} {V : I → T₀ → Wind N}
    {F₀ : I → ℕ → Finset (Point N)} {u₀ : I → Point N → ℝ}

def headroom := exp 40

theorem headroom_pos : 0 < headroom := exp_pos _

theorem headroom_sq : 2 * (exp 64 + 1) ≤ headroom^2 := by
  rw [headroom,sq,← exp_add]
  have h₁ : 4 ≤ exp 16 := by linarith only [add_one_le_exp 16]
  have h₂ : 1 ≤ exp 64 := one_le_exp_iff.mpr (by norm_num)
  have h₃ := mul_le_mul_of_nonneg_right h₁ (exp_pos 64).le
  rw [← exp_add,show (16:ℝ)+64=40+40 by norm_num] at h₃
  linarith only [h₂,h₃]

structure Scene (A : ι → ℝ) (S : Finset (Point N)) (c : I → Point N) (n : ℕ)
    (F₀ : I → ℕ → Finset (Point N)) (u₀ : I → Point N → ℝ) : Prop where
  coef : Coeff A
  sep : Separated c n
  band : ∀ i, Band (c i) (F₀ i)
  coat : ∀ i, Coat n (c i) (u₀ i)
  nest : ∀ i, ∃ a, Nest (c i) a S (F₀ i) n

omit [Fintype I] in
theorem Scene.envelope (g : Scene A S c n F₀ u₀) (i : I) (hp : Calm A S p) :
    ‖weight (focus (u₀ i) (F₀ i) n) p‖^2 ≤ 2 * ‖weight (u₀ i) p‖^2 := by
  rw [focus_energy,two_mul]
  obtain ⟨_,hh⟩ := g.nest i
  exact add_le_add le_rfl ((hh.bound g.coef hp).trans
    (under ((g.band i).lower (g.coat i)) _))

theorem Scene.shares (g : Scene A S c n F₀ u₀) (hv : ∀ x, 0 < v x)
    (hs : ∀ i, Slow n (c i) v) (p : Wind N) :
    ∑ i, (v (c i))^2 * ‖weight (u₀ i) p‖^2 ≤ (exp 64 + 1) * ‖weight v p‖^2 := by
  simp only [norm_weight,mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro x _
  have he := sum_le_sum (s:=univ) fun i _ =>
    mul_le_mul_of_nonneg_right (share_one (g.coat i) hv (hs i) x) (size_nn p x)
  simp only [← sum_mul] at he
  rw [sum_mul] at he
  simp only [mul_assoc] at he
  exact he.trans (mul_le_mul_of_nonneg_right (share_sum g.sep g.coef.dim x)
    (mul_nonneg (sq_nonneg _) (size_nn ..)))

def nearQ (n : ℕ) (F₀ : I → ℕ → Finset (Point N)) (u₀ : I → Point N → ℝ) :=
  fun i => weight (focus (u₀ i) (F₀ i) n)

def farP (n : ℕ) (F₀ : I → ℕ → Finset (Point N)) (u₀ : I → Point N → ℝ) :=
  fun i => weight (escape (u₀ i) (F₀ i) n)

theorem Scene.overlap (g : Scene A S c n F₀ u₀) (hv : ∀ x, 0 < v x)
    (hs : ∀ i, Slow n (c i) v) (hf : Flat S v) :
    Overlap (nearQ n F₀ u₀) (projected A S) (weight v) (fun i => v (c i)) headroom := by
  intro p
  let z := projected A S p
  have he := sum_le_sum (s:=univ) fun i _ => mul_le_mul_of_nonneg_left
    (g.envelope i (projected_calm A S p)) (sq_nonneg (v (c i)))
  unfold Bath.energy nearQ
  simp only [mul_pow]
  refine he.trans ?_
  simp only [mul_left_comm _ (2:ℝ),← mul_sum]
  refine (mul_le_mul_of_nonneg_left (g.shares hv hs z) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul headroom_sq (pow_le_pow_left₀ (norm_nonneg _) (hf.contract A p) _)
    (sq_nonneg _) (sq_nonneg _)

end Exciton.Boreas
