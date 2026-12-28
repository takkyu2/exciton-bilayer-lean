module

public import Exciton.CragWhole
public import Exciton.SquallRun

/-! From initial spatial Hessian control to the final unweighted effective action. -/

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

variable {d₀ : I → ℕ} {k₀ : ℕ} {f₀ : I → T₀ → ℝ}

variable {φ : Wind N → ℝ} {g₀ : Wind N → Wind N}
    {H : Wind N → Wind N →ₗ[ℝ] Wind N}
variable [Fintype T₀] [Nonempty T₀]

def MildField (φ : Wind N → ℝ) (d : ℝ) :=
  ∃ g H, Jet φ g H d ∧ ∀ u : Point N → ℝ, (∀ x, 0 < u x) → (∀ x, Slow 0 x u) →
    ∀ p q, ‖weight u (H p q)‖ ≤ d * ‖weight u q‖

theorem MildField.start (h : MildField φ α) (he : α ≤ 1/64) (A : ι → ℝ) :
    Bounds (tests A N) φ (2*α) := by
  obtain ⟨g,H,j,h₁⟩ := h
  have ht : Frame ([] : List (Wind N)) := ⟨by simp,by simp⟩
  refine Bounds.begin j j.nn (fun W B hw => ?_) (panel_id _ _ _ ht)
  obtain ⟨⟨u,hu,rfl⟩,hb,_⟩ := hw
  exact ⟨hb.reduce (mul_nonneg (by norm_num) j.nn) (by linarith),h₁ _ hu.pos hu.base⟩

def Admissible (A : ι → ℝ) (c : I → Point N) (d₀ : I → ℕ) (p : Wind N) :=
  ∀ i, p ∈ zone A (ball (c i) (rad (clock (d₀ i))))

theorem Waves.complete (g : Waves A a c d₀ V) (f : I → T₀ → ℝ) :
    ∃ k S l, Patch A univ l ∧ (∀ p, Admissible A c d₀ p → p ∈ zone A S) ∧
    Run (tests A N) (Endpoints N) LinearMap.id (whole A N) (zone A S)
      l (Bath.total V) (Bath.total f) (toll k) := by
  obtain ⟨k,S,l,hq,hs,hr⟩ := g.full f
  rw [cap_whole hq] at hr
  exact ⟨k,S,l,hq,hs,hr⟩

theorem Waves.take (g : Waves A a c d₀ V) (f : I → T₀ → ℝ)
    (hφ : MildField φ α) (he : α ≤ 1/64) :
    ∃ l φ' g' H', Patch A univ l ∧ Jet φ' g' H' (1/16) ∧
      ∀ p, Admissible A c d₀ p →
      pool l (addFields (Bath.total V) (Bath.total f) (shell φ)) p = shell φ' (whole A N p) := by
  obtain ⟨k,_,l,hq,hs,hr⟩ := g.complete f
  have hd : 2*α+toll k ≤ 1/16 := by linarith only [he,toll_le k]
  obtain ⟨_,⟨g',H',j,_⟩,hf⟩ := hr φ _ (hφ.start he A) hd
  exact ⟨l,_,g',H',hq,j.enlarge hd,fun p hp => hf p (hs p hp)⟩

end Exciton.Boreas
