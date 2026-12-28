module

public import Exciton.DriftMean
public import Exciton.GaleCompact

/-! Separate the global angular offset on every finite mesh, exactly. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex.Drift
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}


open MeasureTheory Filter Topology Real
variable {W U : (Point N → ℝ) → ℝ} {θ : Point N → ℝ} {K ρ : ι → ℝ} {P : ι → ℕ}


def Invariant (W : (Point N → ℝ) → ℝ) :=
  ∀ (θ : Point N → ℝ) (a : ℝ) (k : Point N → ℤ), W (fun x => θ x+a-k x*(2*π)) = W θ

def gridAvg (m : ℕ) (W : (Point N → ℝ) → ℝ) :=
  (∑ f : Point N → Fin m, W (gridAngle m f)) / (m:ℝ)^Fintype.card (Point N)

def pinnedAvg (W : (Point N → ℝ) → ℝ) :=
  ∫ t in cube (Free N), W (unitAngle t)

open scoped Fin.CommRing

def unpin (N : ι → ℕ) (m : ℕ) [NeZero m] :
    (Fin m × Pinned N (Fin m)) ≃ (Point N → Fin m) where
  toFun u x := extend u.2 x + u.1
  invFun f := (f 0,restrict0 f)
  left_inv := by
    rintro ⟨a,g⟩
    apply Prod.ext
    · simp
    funext i
    simp [restrict0]
  right_inv := by
    intro f
    funext x
    simp [extend_restrict]

omit [DecidableEq ι] [∀ i, NeZero (N i)] in
theorem corner_extend [NeZero m] (g : Pinned N (Fin m)) (x : Point N) :
    extend (corner m g) x = ((extend g x).val:ℝ)/m := by
  by_cases hx : x = 0
  · subst x; simp
  simp [extend,hx,corner]

omit [DecidableEq ι] [∀ i, NeZero (N i)] in
theorem angle_unpin [NeZero m] (a : Fin m) (g : Pinned N (Fin m)) (x : Point N) :
    gridAngle m (unpin N m (a,g)) x = unitAngle (corner m g) x + a.val*(2*π/(m:ℝ)) -
      (((extend g x).val + a.val)/m:ℕ)*(2*π:ℝ) := by
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  rw [unitAngle,corner_extend]
  change ((extend g x + a).val:ℝ) * _ = _
  rw [Fin.val_add]
  have hh : ((((extend g x).val+a.val)%m:ℕ):ℝ) +
      (m:ℝ) * ((((extend g x).val+a.val)/m:ℕ):ℝ) = (extend g x).val + (a.val:ℝ) := by
    exact_mod_cast Nat.mod_add_div ((extend g x).val+a.val) m
  field_simp
  linear_combination hh

omit [DecidableEq ι] [∀ i, NeZero (N i)] in
theorem Invariant.unpin [NeZero m] (h : Invariant W) (a : Fin m) (g : Pinned N (Fin m)) :
    W (gridAngle m (Drift.unpin N m (a,g))) = W (unitAngle (corner m g)) := by
  let k (x : Point N) : ℤ := (((extend g x).val+a.val)/m:ℕ)
  refine (congrArg W ?_).trans (h _ (a.val*(2*π/(m:ℝ))) k)
  funext x
  simpa only [k,Int.cast_natCast] using angle_unpin a g x

theorem Invariant.sums [NeZero m] (h : Invariant W) :
    gridAvg m W = boxMean m (fun t => W (unitAngle t)) := by
  have he : (m:ℝ)^Fintype.card (Point N) = m * (m:ℝ)^Fintype.card (Free N) := by
    have hh := Fintype.card_congr (Drift.unpin N m).symm
    simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Pinned] at hh
    exact_mod_cast hh
  have hh : 0 < (m:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  rw [gridAvg,← (Drift.unpin N m).sum_comp (fun f => W (gridAngle m f)),Fintype.sum_prod_type]
  simp only [h.unpin,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,he,boxMean]
  rw [mul_div_mul_left _ _ hh.ne']

theorem grid_limit (h : Invariant W) (hc : Continuous (fun t => W (unitAngle t))) :
    Tendsto (fun m => gridAvg m W) atTop (𝓝 (pinnedAvg W)) := by
  apply (box_limit hc).congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  let : NeZero m := ⟨hm.ne'⟩
  exact h.sums.symm

end Exciton.Boreas.Vortex.Drift
