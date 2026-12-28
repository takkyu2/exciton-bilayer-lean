module

public import Exciton.TwinSupport
public import Exciton.VortTwin

/-! Bounds for the number of sites on which a new direction can be supported. -/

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

theorem Rings.support (h : Rings S x y F G) (m : ℕ) (hl : Patch A S l)
    (hb : Patch A (S ∪ Blocks (twins x y) (rad m)) (l++b)) (hp : cov b p = p) :
    trim (both F G (m+1)) p = p := by
  have hr : rad m + 1 ≤ rad (m+1) := by rw [rad_succ]; have := rad_pos m; omega
  refine cut_support hl hb hp (cut_extend (h.cut _) ?_)
    ((blocks_inc _ (by omega : rad m ≤ rad (m+1))).trans (h.contains _))
  intro z hz w hw
  obtain ⟨j,hj⟩ := blocks_mem.mp hz
  exact h.contains _ (blocks_mem.mpr ⟨j,(tri _ _ _).trans ((Nat.add_le_add hj hw).trans hr)⟩)

theorem Rings.volume (h : Rings S x y F G) (hd : Fintype.card ι = 2) (m : ℕ) :
    ((both F G m).card:ℝ) ≤ (16*(rad m:ℝ))^2 := by
  obtain ⟨i,j,ht⟩ := Vortex.twins hd
  have hv := card_le_card (h.inside m)
  rw [blocks_twins] at hv
  have hh := hv.trans ((card_union_le ..).trans (Nat.add_le_add (ht.volume ..) (ht.volume ..)))
  have hp := rad_pos m
  exact_mod_cast (hh.trans (by nlinarith [Nat.mul_le_mul_left (rad m) hp] :
    (2*(4*rad m)+1)^2 + (2*(4*rad m)+1)^2 ≤ (16*rad m)^2))

end Exciton.Boreas
