module

public import Exciton.TwinCost

/-! Uniform cost of the electric source restricted to any single planar block. -/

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

open Vortex in
theorem block_eval (hd : Fintype.card ι = 2) (hn : ∀ i, rad n ≤ N i)
    (hc : Coeff A) (hr : distance x y ≤ 3*rad (n+1)) (h : Rings S x y F G)
    (hl : Patch A T l) (hb : Patch A W (l++b)) (hp : cov b p = p)
    (hm : m ≤ n) (ht : m = 0 ∨ Blocks (Boreas.twins x y) (rad m) ⊆ T)
    (hs : m = n ∨ trim (both F G (m+2)) p = p) :
    |pairSignal A x y p| ≤ 10^59 * ‖p‖ := by
  obtain ⟨he,hv⟩ := new_calm hl hb hp
  have hg := hb.cov_in (M:=LinearMap.range (pinnedMap N A 1))
    (fun i _ => grad_in_pinned A zero_lt_one (fun z => if z=i then 1 else 0)) p
  rw [he] at hg
  obtain ⟨t,rfl⟩ := hg
  rw [pinnedMap_grad] at hv hs ⊢
  rw [pairSignal_grad hc,abs_sub_comm]
  rw [blocks_twins,union_subset_iff] at ht
  have ht' := hs.imp_right (fun hh => ⟨_,hh,h.volume hd _⟩ :
    _ → ∃ T, trim T (grad A ((1:ℝ) • extend t)) = grad A ((1:ℝ) • extend t) ∧
      (T.card:ℝ) ≤ (16*(rad (m+2):ℝ))^2)
  have hx := read2_cost hd hn hc hv (ht.imp_right And.left) hm ht'
  have hy := read2_cost hd hn hc hv (ht.imp_right And.right) hm ht'
  have hh := read2_far hd hn hc ((1:ℝ) • extend t) hr
  rw [abs_sub_comm] at hy hh
  refine (abs_sub_le _ _ _).trans ((add_le_add hy ((abs_sub_le _ _ _).trans
    (add_le_add hh hx))).trans ?_)
  linarith only [norm_nonneg (grad A ((1:ℝ) • extend t))]

end Exciton.Boreas
