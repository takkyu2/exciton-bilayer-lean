module

public import Exciton.GaleAngle
public import Exciton.FloeCompact

/-! Translation-averaged long-range order for every three-dimensional compact source layer. -/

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

variable {K₀ : Edge N → Edge N → ℝ} {D β γ : ℝ} {f₀ : ℂ → ℂ}

variable {K ρ : ι → ℝ} {P : ι → ℕ}


open MeasureTheory

def lowWeight (K : ι → ℝ) (P : ι → ℕ) (b : (Edge N → ℝ) → ℝ) (θ : Point N → ℝ) :=
  exp (-spinCost P K 0 θ + b (Trails.slope θ))

theorem gauge_angles (hr : ∀ i, (Q i).scale = √(K i))
    (P : ι → ℕ) (b : (Edge N → ℝ) → ℝ) (t : Pinned N ℝ) :
    angleFactor Q (fun y => -b (inRadians Q y)) (angleMap Q 0 t) =
      lowWeight K P b (unitAngle t) := by
  have hh := bond_map Q P 0 t
  rw [load_zero,show angleBond P 0 (unitAngle t) = Trails.slope (unitAngle t) by
    funext e; simp [angleBond,Trails.slope]] at hh
  rw [angleFactor,hh,sub_neg_eq_add,lowWeight]
  congr 3
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro i _
  have he := congrFun hh (x,i)
  rw [inRadians,Trails.slope] at he
  simp only [Solis.cost,Solis.density,Arc.scale_sq (hr i),Pi.zero_apply,mul_zero,sub_zero]
  rw [← he,Real.cos_neg]

theorem CoolingData.pair (w : CoolingData K) (hd : Fintype.card ι = 3)
    (hb : broad N) (hw : regular N) (h : Centered G c) (b : Basin (spread G) K₀ (sizeR N) D)
    (P : ι → ℕ) (y : Point N) :
    (∫ t in cube (Free N), lossFactor y (unitAngle t) * lowWeight K P b.low (unitAngle t)) ≤
      (1+1/800) * ∫ t in cube (Free N), lowWeight K P b.low (unitAngle t) := by
  have hi := h.extend b w.room
  rw [low_read] at hi
  have hz := w.tuned.for_angles (low_period h b w.arcs) (low_cont h b w.room) 0
  rw [flat_zero] at hz
  have hh := w.tuned.ink.pair hd w.ratios w.low hb hw hi hz y
  simpa only [Function.comp_apply,gauge_angles w.root P] using hh

end Exciton.Boreas.Vortex
