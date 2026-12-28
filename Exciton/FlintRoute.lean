module

public import Exciton.FlintPass

/-! Pull back dual weights and the covariance bound across a geometric generation. -/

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



theorem Keep.panel (h : Keep S Z₁ u) (A : ι → ℝ) (hl : Frame l) :
    Panel A S Z₁ l (weight u) 0 := by
  refine ⟨⟨u,h,rfl⟩,?_,[],by simpa using hl,by simp,rfl⟩
  intro x
  rw [LinearMap.zero_apply,map_zero,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero]
  exact sq_nonneg _

theorem Panel.back (h : Panel A T Z₂ b X 0) (hs : S ⊆ T) (hz : Z₁ ⊆ Z₂) (hl : Frame l) :
    Panel A S Z₁ l X 0 := by
  obtain ⟨⟨_,hu,rfl⟩,_⟩ := h
  exact (hu.restrict hs hz).panel A hl

variable (g : RoundData A a S Z₁ n c π₀) (hm : March A S c (rad n) l b)
include g hm

variable [Fintype T₀] [Nonempty T₀]

theorem RoundData.pair_step (h₀ : 0 ≤ α) (h₁ : α ≤ 1)
    (hv : ∀ i a b, Light (c i) n α (V i a - V i b)) (f : I → T₀ → ℝ) :
    PairedRun (Panel A S Z₁ l) (Panel A (S ∪ Blocks c (rad n)) (more Z₁ c n) (l++b))
      (cap l) (cap (l++b)) (zone A (S ∪ Blocks c (rad n))) (still A (S ∪ Blocks c (rad n)))
      b (Bath.total V) (Bath.total f) (64*(α*headroom)^2) 2 := by
  have hb : ∀ X Y, Reciprocal (Panel A (S ∪ Blocks c (rad n)) (more Z₁ c n) (l++b)) X Y →
      Reciprocal (Panel A S Z₁ l) X Y :=
    fun _ _ h => ⟨h.left.back subset_union_left Set.subset_union_left hm.1.frame.prefix,
      h.right.back subset_union_left Set.subset_union_left hm.1.frame.prefix,h.cancel,h.dual⟩
  have h := (g.pass hm h₀ h₁ hv).paired_run (g.mark_route hm) hb (fun _ hp => hm.1.frame.cross hp)
    (S:=zone A (S ∪ Blocks c (rad n))) (T':=still A (S ∪ Blocks c (rad n)))
    (fun p hp => by rw [hm.1.frame.cap_split]; exact projected_fix hm.1 hp)
    (fun _ hz => screen_fix hz) f
  have he : (cap b).comp (cap l) = cap (l++b) := LinearMap.ext hm.1.frame.cap_split
  rwa [he] at h


end Exciton.Boreas
