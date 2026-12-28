module

public import Exciton.CovePrice

/-! The spatial mean of the squared weight remains bounded, including for winding fields. -/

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

variable {d₀ : I → ℕ} {f₀ : I → T₀ → ℝ}

theorem Rings.mass (hr : Rings S x y F G) (hd : Fintype.card ι = 2) (n : ℕ) :
    ∑ z, bonus (both F G) n z ≤ (rad n:ℝ)^2 := by
  induction n with
  | zero => simp [bonus]
  | succ n ih =>
    simp only [bonus,sum_add_distrib,← mul_sum]
    have he : (∑ z, if z ∈ both F G n then (1:ℝ) else 0) = ((both F G n).card:ℝ) := by
      simp
    rw [he,rad_succ,Nat.cast_mul]
    push_cast
    linarith only [ih,hr.volume hd n,sq_nonneg (rad n:ℝ)]

theorem Rings.spatial (hr : Rings S x y F G) (hd : Fintype.card ι = 2)
    (hb : Vortex.broad N) (ha : rad n ≤ N a) :
    ∑ z, twinWeight F G n z ^ 2 ≤ 2 * (Fintype.card (Point N):ℝ) := by
  have hh : (rad n:ℝ)^2 ≤ (Fintype.card (Point N):ℝ) := by
    exact_mod_cast (Nat.pow_le_pow_left ha 2).trans (hb a)
  simp only [twinWeight,focus_sq,one_pow,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one]
  linarith only [hh,hr.mass hd n]

theorem Rings.flat (hr : Rings S x y F G) (hd : Fintype.card ι = 2)
    (hb : Vortex.broad N) (ha : rad n ≤ N a) (v : ι → ℝ) :
    ‖weight (twinWeight F G n) (Vortex.flat N v)‖ ≤ 2*‖Vortex.flat N v‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  have hh (z : Point N) : sizeAt (Vortex.flat N v) z = ∑ i, (v i)^2 := by
    simp [sizeAt,Fintype.sum_sum_type,Vortex.flat]
  rw [norm_weight,mul_pow,Vortex.flat_norm]
  simp only [hh,← sum_mul,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => sq_nonneg _)
  linarith only [hr.spatial hd hb ha,Nat.cast_nonneg (α:=ℝ) (Fintype.card (Point N))]

end Exciton.Boreas
