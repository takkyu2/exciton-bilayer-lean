module

public import Exciton.PearlTranslate

/-! Interaction of a localized shift with an arbitrary later admissible background. -/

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

variable {e d : ℕ} {τ : ℝ} {P : Wind N → ℂ}

theorem whole_calm (hq : q ∈ zone A S) : Calm A S (whole A N q) := by
  have hz := (zone A S).sub_mem hq (whole_sub A q S)
  rw [sub_sub_cancel] at hz
  have hh : ∀ x, divg A (whole A N q) x = 0 := screen_mem (quiet A N) q
  exact fun x hx => ⟨hz x hx,hh x⟩

theorem Light.interact (h : Light o n α p) (hc : Coeff A) (ha : rad n ≤ N a)
    (hq : q ∈ zone A (ball o (rad n))) :
    |dot (whole A N q) (whole A N p)| ≤ α*‖whole A N q‖ := by
  let F := fun j => ball o (rad j)
  have hf : Band o F := fun _ => ⟨Subset.rfl,ball_inc _ (by omega)⟩
  let u : Point N → ℝ := fun _ => 1
  have hv (z : Point N) : 0 < u z := zero_lt_one
  have he := h.fee hv hf
  have hb := (hf.nest ha (Subset.rfl : ball o (rad n) ⊆ _)).bound hc (whole_calm hq)
  have hu : ‖weight (focus u F n) (whole A N q)‖ ≤ 5*‖whole A N q‖ := by
    have hi : weight u (whole A N q) = whole A N q := wind_ext (by simp [u])
    apply le_of_sq_le_sq _ (by positivity)
    rw [focus_energy,hi,mul_pow]
    linarith only [hb,part_le (F n) (whole A N q),sq_nonneg ‖whole A N q‖]
  have ht : whole A N (whole A N q) = whole A N q :=
    screen_fix (screen_mem (quiet A N) q)
  rw [(whole_mirror A N).symm,ht,← weight_dual (focus_pair hv F n)]
  apply (dot_abs ..).trans
  apply (mul_le_mul_of_nonneg_right hu (norm_nonneg _)).trans
  linarith only [mul_le_mul_of_nonneg_right he (norm_nonneg (whole A N q))]

end Exciton.Boreas
