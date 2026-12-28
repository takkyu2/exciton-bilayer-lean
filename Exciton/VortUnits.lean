module

public import Exciton.VortRadian

/-! The pinned cosine integral in the original orientation and phase per lattice step. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}

open Real Solis
variable {D R Λ : ℝ} {A : ι → ℝ}

variable {Q : ι → Arc} {B : ℕ} {α : ℝ} {φ : Wind N → ℝ} {p : Wind N}

open Filter
variable {d k : ℝ} {K : ι → ℝ}

open Glaze
variable {α β γ : ℝ} {F : (Edge N → ℝ) → ℝ} {r₀ : ι → ℝ}

open MeasureTheory
variable {P : ι → ℕ} {ρ : ι → ℝ}

def unitAngle (t : Pinned N ℝ) (x : Point N) := 2*π*extend t x

def angleBond (P : ι → ℕ) (ρ : ι → ℝ) (θ : Point N → ℝ) (e : Edge N) :=
  θ e.1 - θ (tip e) - 2*(P e.2 * ρ e.2)

def loadTwist (Q : ι → Arc) (P : ι → ℕ) (ρ : ι → ℝ) :=
  fun i => (Q i).scale * (2*(P i * ρ i))

def torque (N P : ι → ℕ) [∀ i, NeZero (N i)] (K ρ : ι → ℝ) :=
  (Fintype.card (Point N):ℝ) * ∑ i, K i * (2*(P i * ρ i))^2

def compactZ (P : ι → ℕ) (K ρ : ι → ℝ) (F : (Edge N → ℝ) → ℝ) :=
  ∫ t in cube (Free N), exp (-spinCost P K ρ (unitAngle t) - F (angleBond P ρ (unitAngle t)))

omit [∀ i, NeZero (N i)] in
theorem bond_map (Q : ι → Arc) (P : ι → ℕ) (ρ : ι → ℝ) (t : Pinned N ℝ) :
    inRadians Q (angleMap Q (loadTwist Q P ρ) t) = angleBond P ρ (unitAngle t) := by
  funext e
  simp only [inRadians,angleMap,loadTwist,Solis.period,delta,diff,angleBond,unitAngle,tip]
  have hp := (Q e.2).positive
  field_simp
  ring

omit [DecidableEq ι] [Fintype ι] in
theorem Arc.scale_sq {k : ℝ} {q : Arc} (h : q.scale = √k) : q.scale^2 = k := by
  have hk : 0 < k := Real.sqrt_pos.mp (h ▸ q.positive)
  rw [h,Real.sq_sqrt hk.le]

theorem compact_identity (h : ∀ i, (Q i).scale = √(K i))
    (P : ι → ℕ) (ρ : ι → ℝ) (F : (Edge N → ℝ) → ℝ) :
    compactZ P K ρ F = angleMass Q (fun y => F (inRadians Q y)) (loadTwist Q P ρ) := by
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp only [angleFactor,bond_map]
  congr 3
  refine sum_congr rfl fun x _ => sum_congr rfl fun i _ => ?_
  have he := congrFun (bond_map Q P ρ t) (x,i)
  rw [inRadians,angleBond] at he
  simp only [Solis.cost,Solis.density,Arc.scale_sq (h i)]
  rw [← he,Real.cos_neg]

theorem torque_norm (h : ∀ i, (Q i).scale = √(K i)) (N P : ι → ℕ)
    [∀ i, NeZero (N i)] (ρ : ι → ℝ) :
    (Fintype.card (Point N):ℝ) * (∑ i, (loadTwist Q P ρ i)^2) = torque N P K ρ := by
  simp only [loadTwist,torque,mul_pow,Arc.scale_sq (h _)]

omit [DecidableEq ι] [Fintype ι] in
theorem load_zero (Q : ι → Arc) (P : ι → ℕ) : loadTwist Q P 0 = 0 := by
  funext i; simp [loadTwist]

omit [DecidableEq ι] [Fintype ι] in
theorem load_neg (Q : ι → Arc) (P : ι → ℕ) (ρ : ι → ℝ) :
    loadTwist Q P (-ρ) = -loadTwist Q P ρ := by
  funext i; simp [loadTwist]

end Exciton.Boreas.Vortex
