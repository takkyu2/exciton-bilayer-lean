module

public import Exciton.FloeSaturate

/-! Control a nonuniform source at a single restoration center on every layer. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}


open Real Glaze Knots Torus.Trails
variable {G : ℂ → (Point N → ℝ) → ℝ} {c ξ η u v : ℝ} {i₀ j₀ : Point N} {k : ℕ}
    {e f : Edge N} {A : Edge N → ℝ} {Q : ι → Arc} {p : Wind N}

structure Layers (G : ℂ → (Point N → ℝ) → ℝ) (c : ℝ) : Prop where
  pos : 0 < c
  dim : Fintype.card ι ≤ 3
  small : c ≤ 1/10^90
  round : FullRound G c
  pieces : ∀ x : ℝ, |x| ≤ 1/4 → ∀ i k,
    SmallPiece distance i k (128*c) (withLayer G distance i (pre (Point N) i) k x)

def oneLayer (G : ℂ → (Point N → ℝ) → ℝ) (i : Point N) (k : ℕ)
    (A : Edge N → ℝ) (x : ℝ) := portion G (Saddle.clip x) i k A

def layerSum (G : ℂ → (Point N → ℝ) → ℝ) (i : Point N) (A : Edge N → ℝ) (x : ℝ) :=
  ∑ k ∈ range (last N+1), oneLayer G i k A x

namespace Layers
variable (h : Layers G c)
include h

theorem mixed (A : Edge N → ℝ) (i : Point N) (k : ℕ) (e : Edge N) (x u v : ℝ) :
    |oneLayer G i k (A+Pi.single e u) (x+v) - oneLayer G i k (A+Pi.single e u) x -
      (oneLayer G i k A (x+v) - oneLayer G i k A x)| ≤ fee c i k e * |u| * (17*|v|) := by
  let a := Saddle.clip (x+v)
  let b := Saddle.clip x
  have he := (h.round i k).mixed (Saddle.clip_range x) (Saddle.clip_range (x+v))
    (Trails.chart i k A) (Trails.chart i k (Pi.single e u))
  have hn := fee_le h.pos.le i k e u
  have hc : 0 ≤ 1040*(c*(1/16:ℝ)^k)*(∑ j, |Trails.chart i k (Pi.single e u) j|) := by
    have := h.pos
    positivity
  have hl : |a-b| ≤ 17*|v| := by simpa only [add_sub_cancel_left] using Saddle.clip_lip x (x+v)
  have hh := he.trans (mul_le_mul hn hl (abs_nonneg _) (hc.trans hn))
  simp only [oneLayer,portion,transfer,chart_add]
  rw [show ∀ a b c d : ℝ, a-b-(c-d) = a-c-(b-d) from fun _ _ _ _ => by ring]
  exact hh

theorem bend (i : Point N) (k : ℕ) (A : Edge N → ℝ) :
    Saddle.Bend (oneLayer G i k A) (40000*(c*(1/16:ℝ)^k)) := by
  have := h.pos
  exact Saddle.saturate (H:=fun x => portion G x i k A) (by positivity)
    (fun _ _ hx hy => (h.round i k).lip hx hy (Trails.chart i k A))
    (fun _ _ hx hu => (h.round i k).bend hx hu (Trails.chart i k A))

end Layers

end Exciton.Boreas.Vortex
