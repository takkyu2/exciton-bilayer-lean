module

public import Exciton.CragRound
public import Exciton.CragSize
public import Exciton.CragReturn

/-! Input activity and the spatial tests required for one trinary averaging step. -/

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

variable (g : RoundData A a S Z₁ n c π₀) (hm : March A S c (rad n) l b)
include g hm

theorem RoundData.route (i : I) :
    Routes (Panel A S Z₁ l) b (1/16) (farP n (windows π₀ c) (coats π₀ c n) i) 0 := by
  refine test_route hm (g.keep i) ?_
  have hv := hm.progress g.sep (g.side i) g.stamp (i₀:=i) ⟨i,rfl⟩ (g.flat i)
  exact hv.safe g.coef ((g.scene.band i).lower (g.scene.coat i)) (g.scene.coat i).pos

theorem RoundData.light (i : I) (hp : Light (c i) n α p) :
    ‖farP n (windows π₀ c) (coats π₀ c n) i (cap b (cap l p))‖ ≤ α := by
  rw [hm.1.frame.cap_split]
  obtain ⟨T,ht,hs,hu⟩ := hm.progress g.sep (g.side i) g.stamp (i₀:=i) ⟨i,rfl⟩ (g.flat i)
    b [] (List.append_nil b).symm
  have hh := g.scene.coat i
  exact (hs.small g.coef ht hu ((g.scene.band i).lower hh) hh.pos p).trans
    (hp.fee hh.pos (g.scene.band i))

theorem RoundData.input (hv : ∀ i a b, Light (c i) n α (V i a - V i b))
    (i : I) (s t : T₀) :
    ‖farP n (windows π₀ c) (coats π₀ c n) i
      (cap b (cap l (V i s)) - cap b (cap l (V i t)))‖ ≤ α := by
  rw [← map_sub,← map_sub]
  exact g.light hm i (hv i s t)

end Exciton.Boreas
