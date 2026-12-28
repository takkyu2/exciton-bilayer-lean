module

public import Exciton.CragLocal

/-! The spatial Gaussian and trinary criterion with all weights and subspaces instantiated. -/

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


variable [Fintype T₀] [Nonempty T₀]
variable (g : RoundData A a S Z₁ n c π₀) (hm : March A S c (rad n) l b)
include g hm

omit [Fintype T₀] [Nonempty T₀] in
theorem RoundData.pass (h₀ : 0 ≤ α) (h₁ : α ≤ 1)
    (hv : ∀ i a b, Light (c i) n α (V i a - V i b)) :
    Passage (Panel A S Z₁ l) (Panel A (S ∪ Blocks c (rad n)) (more Z₁ c n) (l++b))
      b (projected A (S ∪ Blocks c (rad n))) (fun i s => cap b (cap l (V i s)))
      (farP n (windows π₀ c) (coats π₀ c n))
      (nearQ n (windows π₀ c) (coats π₀ c n)) (matrix c n) α headroom := by
  have he := g.input hm hv
  have hc := g.scene
  refine ⟨hm.1.frame.suffix,projected_mirror ..,h₀,headroom_pos.le,hc.pair,he,
    hc.apart h₁ he,matrix_nn c n,g.route hm,panel_id _ _ _ hm.1.frame,fun W B hb => ?_⟩
  have hr := retreat hm hb
  obtain ⟨⟨u,hu,rfl⟩,ht,_⟩ := hb
  have hs (i : I) : Slow n (c i) u := hu.prior _ _ (Or.inr ⟨i,rfl⟩)
  exact ⟨hc.cover hu.pos hs hu.flat,ht,hu.flat.contract A,hr⟩

theorem RoundData.step (h₀ : 0 ≤ α) (h₁ : α ≤ 1)
    (hv : ∀ i a b, Light (c i) n α (V i a - V i b)) (f : I → T₀ → ℝ) :
    Run (Panel A S Z₁ l) (Panel A (S ∪ Blocks c (rad n)) (more Z₁ c n) (l++b))
      (cap l) (cap (l++b)) (zone A (S ∪ Blocks c (rad n))) b (Bath.total V)
      (Bath.total f) (32*(α*headroom)^2) := by
  have h := (g.pass hm h₀ h₁ hv).run (fun _ hp => hm.1.frame.cross hp)
    (S:=zone A (S ∪ Blocks c (rad n)))
    (fun p hp => by rw [hm.1.frame.cap_split]; exact projected_fix hm.1 hp) f
  have he : (cap b).comp (cap l) = cap (l++b) := LinearMap.ext hm.1.frame.cap_split
  rwa [he] at h

end Exciton.Boreas
