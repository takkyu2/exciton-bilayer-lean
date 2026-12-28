module

public import Exciton.CragChart

/-! Reuse the same constant in all earlier Gaussian integrations for a later test. -/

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

variable {Z₁ Z₂ : Set (Point N × ℕ)} {t₀ : List (Wind N)}


theorem retreat (hm : March A S c (rad n) l b)
    (ht : Panel A (S ∪ Blocks c (rad n)) (more Z₁ c n) (l++b) X Y) :
    Routes (Panel A S Z₁ l) b (1/16) X
      ((projected A (S ∪ Blocks c (rad n))).comp
      (Y.comp (projected A (S ∪ Blocks c (rad n))))) := by
  obtain ⟨⟨u,hu,rfl⟩,hy,t,hf,hz,rfl⟩ := ht
  let T := S ∪ Blocks c (rad n)
  have he : ∀ p ∈ t, projected A T p = p := fun p hp =>
    patch_next hm.1 hf hp (zone_inc A (subset_univ T) (hz p hp))
  rw [(projected_mirror A T).scale_cov he]
  have hc : ∀ x y, b = x++y → ∀ p, cov (l++x) (weight u p) = weight u (cov (l++x) p) := by
    intro x y hh
    obtain ⟨_,hq',_,hs⟩ := hm.2 x y hh
    exact (hu.flat.mono hs).commCov hq'
  have hs := hf.future hc hy (by norm_num)
  refine ⟨⟨⟨_,hu.restrict subset_union_left Set.subset_union_left,rfl⟩,hs.self,
    b++t,by rwa [← List.append_assoc],?_,(cov_append ..).symm⟩,hs⟩
  intro p hp
  rcases List.mem_append.mp hp with hp|hp
  · exact patch_member hm.1 (List.mem_append.mpr (Or.inr hp)) _
  exact hz p hp

theorem test_route (hm : March A S c (rad n) l b)
    (hu : Keep S Z₁ u) (hs : Safe (weight u) 0 b (1/16)) :
    Routes (Panel A S Z₁ l) b (1/16) (weight u) 0 := by
  refine ⟨⟨⟨_,hu,rfl⟩,hs.self,b,hm.1.frame,?_,zero_add _⟩,hs⟩
  exact fun _ hp => patch_member hm.1 (List.mem_append.mpr (Or.inr hp)) _

theorem finish_route (h : Patch A univ (l++b)) :
    Routes (Panel A S Z₁ l) b (1/16) LinearMap.id 0 := by
  have hs := h.frame.suffix.safe (by norm_num : (0:ℝ) ≤ 1/16) (by norm_num)
  refine ⟨⟨(panel_id A S Z₁ h.frame.prefix).1,hs.self,b,h.frame,?_,zero_add _⟩,hs⟩
  exact fun _ hp => patch_member h (List.mem_append.mpr (Or.inr hp)) _

end Exciton.Boreas
