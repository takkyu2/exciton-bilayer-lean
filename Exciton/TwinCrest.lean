module

public import Exciton.TwinEval

/-! Crest estimates for individual blocks of the two-center schedule. -/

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

structure Voltage (A : ι → ℝ) (x y : Point N) (n : ℕ) (P : Wind N → ℂ) (τ : ℝ) : Prop where
  dim : Fintype.card ι = 2
  radius : ∀ i, rad n ≤ N i
  coeff : Coeff A
  reach : distance x y ≤ 3*rad (n+1)
  nn : 0 ≤ τ
  small : τ ≤ 1/1000000
  phase : ∀ p, ‖P p‖ ≤ τ / 10^59 * |Vortex.pairSignal A x y p|

theorem Voltage.crest (g : Voltage A x y n P τ) (h : Rings S x y F G)
    (hl : Patch A T l) (hb : Patch A W (l++b))
    (hm : m ≤ n) (ht : m = 0 ∨ Blocks (twins x y) (rad m) ⊆ T)
    (hs : ∀ p, cov b p = p → m = n ∨ trim (both F G (m+2)) p = p) :
    Crest (weight (twinWeight F G n)) P b (gain m n) τ := by
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp (by rw [g.dim]; decide : 0 < Fintype.card ι)
  refine ⟨gain_pos ..,g.nn,g.small,fun p hp =>
    h.upper hm ((rad_mono hm).trans (g.radius a)) g.coeff (new_calm hl hb hp).2 ht,
    fun p hp => twin_dual ((hs p hp).imp_left (by omega)),fun p hp => ?_⟩
  exact (g.phase p).trans ((mul_le_mul_of_nonneg_left
    (block_eval g.dim g.radius g.coeff g.reach h hl hb hp hm ht (hs p hp))
      (div_nonneg g.nn (by norm_num))).trans_eq (by ring))

theorem Rings.support_later (h : Rings S x y F G) (m : ℕ) (hl : Patch A S l)
    (hb : Patch A (S ∪ Blocks (twins x y) (rad m)) (l++(t₀++b))) (hp : cov b p = p) :
    trim (both F G (m+1)) p = p := by
  apply h.support m hl hb
  have he := hb.frame.suffix.left p
  rw [hp] at he
  rw [cov_append,LinearMap.add_apply,hp,he,add_zero]

end Exciton.Boreas
