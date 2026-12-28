module

public import Exciton.TwinFork

/-! A single spatial weight stable throughout the simultaneous growth of two gradient patches. -/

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



variable {x₀ y₀ : Point N} {W : Finset (Point N)} {k₀ : ℕ}

def twinWeight (F G : ℕ → Finset (Point N)) (n : ℕ) :=
  focus (fun _ => 1) (both F G) n

omit [DecidableEq ι] [∀ i, NeZero (N i)] in
theorem twin_pos (F G : ℕ → Finset (Point N)) (n : ℕ) (z : Point N) :
    0 < twinWeight F G n z :=
  focus_pos (fun _ => zero_lt_one) _ _ _

theorem twin_norm (F G : ℕ → Finset (Point N)) (n : ℕ) (p : Wind N) :
    ‖weight (twinWeight F G n) p‖^2 = ‖p‖^2 + extra (both F G) n p := by
  rw [twinWeight,focus_energy,show weight (fun _ => 1) p = p from wind_ext (by simp)]

theorem Rings.stack (h : Rings S x y F G) (hr : Round S T (twins x y)) (ha : rad n ≤ N a)
    (hc : Coeff A) (hq : Patch A T l) (p : Wind N) :
    extra (both F G) n (cov l p) ≤ 14 * extra (both F G) n p + 7 * part (both F G n) p +
      part (both F G n) (cov l p) / 16 := by
  induction n with
  | zero =>
    rw [extra_zero,extra_zero]
    linarith only [part_nn (both F G 0) p,part_nn (both F G 0) (cov l p)]
  | succ n ih =>
    rw [extra_succ,extra_succ]
    linarith only [ih ((rad_mono (Nat.le_succ n)).trans ha),h.step hr ha hc hq (Nat.lt_succ_self _) p,
      part_nn (both F G (n+1)) p,part_nn (both F G (n+1)) (cov l p)]

theorem Rings.contract (h : Rings S x y F G) (hr : Round S T (twins x y)) (ha : rad n ≤ N a)
    (hc : Coeff A) (hq : Patch A T l) (p : Wind N) :
    ‖weight (twinWeight F G n) (cov l p)‖ ≤ 4*‖weight (twinWeight F G n) p‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,twin_norm,twin_norm]
  linarith only [pow_le_pow_left₀ (norm_nonneg _) (hq.frame.contract p) 2,h.stack hr ha hc hq p,
    part_le (both F G n) p,part_le (both F G n) (cov l p),extra_nn (both F G) n p,sq_nonneg ‖p‖]

end Exciton.Boreas
