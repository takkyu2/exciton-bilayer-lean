module

public import Exciton.TwinPath

/-! All prefixes of a two-center integration preserve the chosen spatial estimates. -/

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

theorem Rings.path (h : Rings S x y F G) (ha : rad n ≤ N a) (hc : Coeff A)
    (hu : Keep S Z₁ (twinWeight F G n)) (hp : Pathway A S (twins x y) l b) :
    ClearPath (Panel A S Z₁ l) (weight (twinWeight F G n)) b := by
  intro t v he
  obtain ⟨T,hq,_⟩ := hp t v he
  have hs : Safe (weight (twinWeight F G n)) 0 t (1/16) := by
    apply cov_safe (m:=l)
    intro u w hw
    obtain ⟨_,hm,hr⟩ := hp u (w++v) (by rw [he,hw,List.append_assoc])
    exact h.contract hr ha hc hm
  refine ⟨hq.frame.suffix,⟨⟨⟨_,hu,rfl⟩,hs.self,t,hq.frame,?_,zero_add _⟩,hs⟩⟩
  exact fun _ ht => patch_member hq (List.mem_append.mpr (Or.inr ht)) _

theorem Rings.dual_cov (h : Rings S x y F G) (ha : rad n ≤ N a) (hc : Coeff A)
    (hr : Round S T (twins x y)) (hq : Patch A T l) (p : Wind N) :
    ‖weight ((twinWeight F G n)⁻¹) (cov l p)‖ ≤ 4 * ‖weight ((twinWeight F G n)⁻¹) p‖ := by
  have he (x) : twinWeight F G n x * ((twinWeight F G n)⁻¹) x = 1 :=
    mul_inv_cancel₀ (twin_pos _ _ _ _).ne'
  exact cov_dual (weight_dual he) (by norm_num) (h.contract hr ha hc hq) (weight_inv he) p

theorem Rings.dual_cap (h : Rings S x y F G) (ha : rad n ≤ N a) (hc : Coeff A)
    (hr : Round S T (twins x y)) (hq : Patch A T l) (p : Wind N) :
    ‖weight ((twinWeight F G n)⁻¹) (cap l p)‖ ≤ 5 * ‖weight ((twinWeight F G n)⁻¹) p‖ := by
  rw [cap_apply,map_sub]
  exact (norm_sub_le ..).trans (by linarith only [h.dual_cov ha hc hr hq p])

end Exciton.Boreas
