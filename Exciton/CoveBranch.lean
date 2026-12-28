module

public import Exciton.CoveComparison
public import Exciton.PearlTranslate

/-! Discharge every nonsmooth integer label given the three central integrals. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}


open Glaze MeasureTheory Filter Topology Real
variable {A : ι → ℝ} {Λ D R α β γ ε : ℝ} {φ ψ f g : Wind N → ℝ}
    {p w : Wind N} {l₀ : List (Wind N)} {B : ℕ}

variable {F : List (ℕ × Packet N)} {L : List (Packet N)}
    {a : ι} {c : Row F → Point N} {e : Row F → Edges N} {J : Type} [Fintype J]

variable {I : Type} [Fintype I] {d₀ : I → ℕ} {V : I → Label → Wind N}
    {f₀ : I → Label → ℝ} {c₀ : I → Point N}
    {T : Tail L J} {σ : I → Label} {r₀ : Wind N → ℝ}

variable {F₁ F₂ : ℕ → Finset (Point N)} {k : ℕ} {τ : Label}
    {z₀ : J × (ι → ℤ)}

variable {Z₀ M₀ C₀ : Wind N → ℝ} {S₀ : Wind N → Prop}


abbrev remoteCenter (A : ι → ℝ) (Λ : ℝ) (c : Row F → Point N) (e : Row F → Edges N)
    (x y : Point N) :=
  remoteAt A Λ c (genAt F) x y (shifts A Λ F e) (fees F)

theorem GaussianDomain.branch (d : GaussianDomain A N Λ) (h : Ready B D R F L)
    (hc : Cold B D R Λ) (hs : Suite A Λ a F c e) (T : Tail L J)
    (hr : Outlook A a x y (scaleRank (distance x y)) r₀ F₁ F₂ X)
    (hf : Tame φ) (hg : Tame g)
    (hu : SignalBound (whole A N) (Admissible A (farMap c (genAt F) x y c)
      (farMap c (genAt F) x y (genAt F))) r₀
      (remoteCenter A Λ c e x y (shell φ))
      (remoteCenter A Λ c e x y (observed φ f))
      (remoteCenter A Λ c e x y (observed φ g)))
    (hm : 3/4 * remoteCenter A Λ c e x y (shell φ) 0 ≤
      remoteCenter A Λ c e x y (observed φ f) 0) :
    combined A Λ (L++F.map Prod.snd) (shell φ) 0 ≤
      2 * upkeep^(scaleRank (distance x y)+1) *
        combined A Λ (L++F.map Prod.snd) (observed φ g) 0 := by
  refine (hs.front h hc x y).comparison hr hu (d.central_pos hf _).le hm h hc
    ((rank_mono (distance_sum _ _)).trans (rank_last _)) (fun z i => ?_) (fun σ z => ?_)
    (d.distribute hs T hf.envelope x y) (d.distribute hs T (hf.mark hg) x y)
  · exact T.admissible h hc hs z i.val
  exact Admissible.add (hs.waves.closeSum x y none (fun _ => rfl) σ)
    (fun i => T.admissible h hc hs z i.val)

end Exciton.Boreas.Vortex
