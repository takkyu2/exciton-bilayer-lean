module

public import Exciton.RidgeEnvelope

/-! A uniform bound for the projection in both weights, including all intermediate frames. -/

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


theorem Stack.focused (g : Stack o a S F n) (hc : Coeff A) (hq : Patch A S l)
    (hu : Flat S u) (he : ∀ x ∈ F n, u x = 1) (p : Wind N) :
    ‖weight (focus u F n) (cov l p)‖ ≤ 4 * ‖weight (focus u F n) p‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,focus_energy,focus_energy]
  have hv := pow_le_pow_left₀ (norm_nonneg _) (hu.onCov hq p) 2
  linarith only [hv,g.bound hc hq p,under he p,under he (cov l p),extra_nn F n p,
    sq_nonneg ‖weight u p‖]

theorem Stack.dual (g : Stack o a S F n) (hc : Coeff A) (hq : Patch A S l)
    (hu : Flat S u) (he : ∀ x ∈ F n, u x = 1) (hp : ∀ x, 0 < u x) (p : Wind N) :
    ‖weight (escape u F n) (cov l p)‖ ≤ 4 * ‖weight (escape u F n) p‖ :=
  cov_dual (weight_dual (focus_pair hp F n)) (by norm_num)
    (g.focused hc hq hu he) (weight_inv (focus_pair hp F n)) p

theorem Stack.small (g : Stack o a S F n) (hc : Coeff A) (hq : Patch A S l)
    (hu : Flat S u) (he : ∀ x ∈ F n, u x = 1) (hp : ∀ x, 0 < u x) (p : Wind N) :
    ‖weight (escape u F n) (cap l p)‖ ≤ 5 * ‖weight (escape u F n) p‖ := by
  rw [cap_apply,map_sub]
  exact (norm_sub_le ..).trans (by linarith only [g.dual hc hq hu he hp p])

def Progress (o : Point N) (a : ι) (F : ℕ → Finset (Point N)) (n : ℕ)
    (A : ι → ℝ) (u : Point N → ℝ) (l b : List (Wind N)) :=
  ∀ t v, b = t++v → ∃ S, Patch A S (l++t) ∧ Stack o a S F n ∧ Flat S u

theorem Progress.safe (g : Progress o a F n A u l b) (hc : Coeff A)
    (he : ∀ x ∈ F n, u x = 1) (hp : ∀ x, 0 < u x) :
    Safe (weight (escape u F n)) 0 b (1/16) := by
  apply cov_safe (m:=l)
  intro t v ht
  obtain ⟨_,hq,hg,hu⟩ := g _ _ ht
  exact hg.dual hc hq hu he hp

end Exciton.Boreas
