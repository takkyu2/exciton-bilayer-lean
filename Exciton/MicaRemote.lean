module

public import Exciton.MicaTrack
public import Exciton.CragFinish

/-! A common background law for every weighted observation after removing remote shifts. -/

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

variable [Fintype T₀] [Nonempty T₀]

theorem Waves.remote (g : Waves A a c d₀ V) (he : ∀ i, 20 ≤ d₀ i)
    (ho : Outlying c d₀ Y₀) (f : I → T₀ → ℝ) :
    ∃ k S Z₁ π₀ l, Seen c d₀ k S Z₁ ∧ Stamp S π₀ (clock k) Y₀ ∧ Patch A S l ∧
      (∀ p, (∀ i, p ∈ zone A (ball (c i) (rad (clock (d₀ i))))) → p ∈ zone A S) ∧
      JointRun (tests A N) (Panel A S Z₁ l) LinearMap.id (cap l) (zone A S)
        (still A S) l (Bath.total V) (Bath.total f) (payment k) := by
  obtain ⟨k,hk⟩ := prior_done d₀
  obtain ⟨S,_,_,_,hs,_,ht,hq,hr⟩ := g.marked he ho f k
  rw [hk] at hr
  refine ⟨k,S,_,_,_,hs,ht,hq,fun p hp x hx => ?_,
    hr.reindex (directions I T₀) (directions_sum V) (directions_sum f)⟩
  obtain ⟨i,_,hi⟩ := hs.cover x hx
  exact hp i x (mem_ball.mpr hi)

end Exciton.Boreas
