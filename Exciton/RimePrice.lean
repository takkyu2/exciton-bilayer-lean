module

public import Exciton.RimeLocal

/-! The price of one full layer is quadratic in the size of a single translated input. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Glaze
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W B C L M : E →ₗ[ℝ] E} {A F : E → E} {z x y : E} {d c u v : ℝ}

open MeasureTheory Filter Topology
variable {f : E → ℝ} {g : E → E} {H : E → E →ₗ[ℝ] E} {a w : E}
    {s t K D : ℝ} {p : ℝ → ℝ}

open Bath Function
variable {I T : Type} [Fintype I] [DecidableEq I] [Fintype T] [Nonempty T]
    {R : I → I → ℝ} {b b' : I → ℝ} {ρ : (I → T) → ℝ} {q : (I → T) → E}
    {U : (I → T) → E → ℝ} {G : (I → T) → E → E}

variable {V : I → T → E} {k : I → T → ℝ}

variable {P Q : I → E →ₗ[ℝ] E} {α β γ : ℝ}


structure Cover (Q : I → E →ₗ[ℝ] E) (L W : E →ₗ[ℝ] E) (R : I → I → ℝ)
    (β : ℝ) : Prop where
  symm : ∀ x y, dot x (W y) = dot (W x) y
  pair : ∃ M b b', (∀ x, M (W x) = x) ∧ Small R b ∧ (∀ i, b i * b' i = 1) ∧
    Overlap Q L W b β ∧ Overlap Q L M b' β

structure Layer (P Q : I → E →ₗ[ℝ] E) (L : E →ₗ[ℝ] E) (V : I → T → E)
    (H : E → E →ₗ[ℝ] E) (R : I → I → ℝ) (α β : ℝ) : Prop where
  mirror : Mirror L
  pos : 0 ≤ α
  weight : 0 ≤ β
  nn : ∀ i j, 0 ≤ R j i
  dist : Apart Q V α R
  test : Localized P Q V H α

omit [DecidableEq I] in
theorem cover_id (hs : Small R (fun _ => 1))
    (ho : Overlap Q L LinearMap.id (fun _ => 1) β) : Cover Q L LinearMap.id R β :=
  ⟨fun _ _ => rfl,LinearMap.id,(fun _ => 1),(fun _ => 1),fun _ => rfl,
    hs,fun _ => one_mul _,ho,ho⟩

variable [FiniteDimensional ℝ E]

theorem Layer.price (h : Layer P Q L V H R α β) (j : Jet f g H D)
    (ho : Cover Q L W R β) (k : I → T → ℝ) :
    ChargeBound W L f g (Bath.total V) (Bath.total k) 0 (8 * (α*β)^2) 0 := by
  obtain ⟨M,b,b',hm,hs,hb,h₁,h₂⟩ := ho.pair
  have hα := h.pos
  have hβ := h.weight
  rw [show 8 * (α*β)^2 = 2 * (2*α*β) * (2*α*β) by ring]
  exact charge_dobrushin (j.influence h.nn (h.test.mixed h.dist) _ _) hs hb
    (by positivity) (by positivity) (j.sensitive h.mirror (h.test.test h₁))
    (j.sensitive h.mirror (h.test.test h₂)) ho.symm hm

def layerF (L : E →ₗ[ℝ] E) (V : I → T → E) (k : I → T → ℝ) (f : E → ℝ) :=
  fee (shiftedU L f (Bath.total V) (Bath.total k))

def layerG (L : E →ₗ[ℝ] E) (V : I → T → E) (k : I → T → ℝ) (f : E → ℝ) (g : E → E) :=
  sway (shiftedU L f (Bath.total V) (Bath.total k)) (slopes L g (Bath.total V))

def layerH (L : E →ₗ[ℝ] E) (V : I → T → E) (k : I → T → ℝ) (f : E → ℝ) (g : E → E)
    (H : E → E →ₗ[ℝ] E) :=
  rangeH (shiftedU L f (Bath.total V) (Bath.total k)) (slopes L g (Bath.total V))
    (jets L H (Bath.total V))

theorem Layer.jet (h : Layer P Q L V H R α β) (j : Jet f g H D)
    (ho : Cover Q L LinearMap.id R β) (k : I → T → ℝ) :
    Jet (layerF L V k f) (layerG L V k f g) (layerH L V k f g H) (D+8*(α*β)^2) :=
  (h.price j ho k).jet h.mirror j (by positivity)

theorem Layer.graph (h : Layer P Q L V H R α β) (j : Jet f g H D)
    (ho : Cover Q L W R β) (k : I → T → ℝ)
    (hd : 0 ≤ d) (hb : Fits W B (d + 32*(α*β)^2)) (hc : ∀ y, ‖W (L y)‖ ≤ ‖W y‖)
    (hg : ∀ x, Graph W (L.comp (B.comp L)) (H x) 0 d 0) (x : E) :
    Graph W B (layerH L V k f g H x) 0 (d + 32*(α*β)^2) 0 := by
  rw [show (32:ℝ) = 4*8 by norm_num,mul_assoc] at hb ⊢
  exact (h.price j ho k).graph hd (by positivity) hb hc (by rw [map_zero]; exact hg) x


end Exciton.Glaze
