module

public import Exciton.TwinPanel

/-! New orthogonal gradients are harmonic on the old patch and localized by its cuts. -/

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

theorem new_calm (hl : Patch A S l) (hb : Patch A T (l++b)) (hp : cov b p = p) :
    cov (l++b) p = p ∧ Calm A S p := by
  have ht : cap l p = p := by
    have he : cap l (cov b p) = cov b p := map_cov (fun _ ha => hb.frame.cross ha) _
    rwa [hp] at he
  have hv : cov l p = 0 := by rw [cap_apply] at ht; exact sub_eq_self.mp ht
  have hh : cov (l++b) p = p := by rw [cov_append,LinearMap.add_apply,hp,hv,add_zero]
  exact ⟨hh,by rw [← ht]; exact cap_still hl (hh ▸ cov_zone hb p S)⟩

theorem cut_extend (h : Cut S W) (ht : ∀ x ∈ T, ∀ z, distance x z ≤ 1 → z ∈ W) :
    Cut (S ∪ T) W := by
  intro x hx i
  rcases mem_union.mp hx with hx|hx
  · exact h x hx i
  have he : distance x x = 0 := by simp [distance,Plane.rad]
  have h₁ := ht x hx _ ((along x x i).1.trans (by omega))
  have h₂ := ht x hx _ ((back x x i).1.trans (by omega))
  simp only [ht _ hx x (by omega),h₁,h₂,ite_true,and_self]

theorem cut_support (hl : Patch A S l) (hb : Patch A (S∪T) (l++b)) (hp : cov b p = p)
    (h : Cut (S∪T) W) (ht : T ⊆ W) : trim W p = p := by
  obtain ⟨he,hc⟩ := new_calm hl hb hp
  have h₀ := hb.zero (x:=p-trim W p) (fun x hx => by
    rw [map_sub,star_dot,star_dot,trim,Flat.div h hx]
    rcases mem_union.mp hx with hs|hs
    · rw [(hc x hs).2,mul_zero,sub_zero]
    rw [ite_eq_left (ht hs),one_mul,sub_self])
  rw [map_sub,trim,Flat.commCov h hb,he] at h₀
  exact (sub_eq_zero.mp h₀).symm

end Exciton.Boreas
