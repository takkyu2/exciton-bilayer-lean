module

public import Exciton.VortChoose
public import Exciton.Circle

/-! Read the lifted variables in the oriented radians of the microscopic angular representation. -/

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

def inRadians (Q : ι → Arc) (y : Point N → ι → ℝ) (e : Edge N) :=
  -(y e.1 e.2 / (Q e.2).scale)

def radianMap (N : ι → ℕ) (Q : ι → Arc) : Wind N →ₗ[ℝ] (Edge N → ℝ) where
  toFun p := inRadians Q (physical p)
  map_add' p q := by
    funext e
    change -(physicalMap N (p+q) e / _) = -(physicalMap N p e / _) + -(physicalMap N q e / _)
    rw [map_add,Pi.add_apply,add_div,neg_add]
  map_smul' c p := by
    funext e
    change -(physicalMap N (c • p) e / _) = c * -(physicalMap N p e / _)
    rw [map_smul,Pi.smul_apply,smul_eq_mul,mul_div_assoc,mul_neg]

theorem Arc.one (q : Arc) : 1 ≤ q.scale := by rw [q.power]; exact one_le_pow₀ q.data.d1

theorem radian_sq (Q : ι → Arc) (p : Wind N) :
    ∑ e, (radianMap N Q p e)^2 ≤ 65*‖p‖^2 := by
  refine le_trans (sum_le_sum fun e _ => ?_) (physical_sq p)
  change (-(physicalMap N p e / (Q e.2).scale))^2 ≤ _
  rw [neg_sq,div_pow]
  exact div_le_self (sq_nonneg _) (one_le_pow₀ (Q e.2).one)

omit [DecidableEq ι] [Fintype ι] [∀ i, NeZero (N i)] in
theorem radian_weight (Q : ι → Arc) (w : Point N → ℝ) (p : Wind N) (e : Edge N) :
    radianMap N Q (weight w p) e = w e.1 * radianMap N Q p e := by
  change -(physicalMap N (weight w p) e / _) = _ * -(physicalMap N p e / _)
  rw [physical_weight,mul_div_assoc,mul_neg]

theorem radian_rectangles (Q : ι → Arc) (h : Knots.FlatBound F (rawMatrix N ι α))
    (ha : 0 ≤ α) : Rectangles (readFee (fun y => F (inRadians Q y))) (65*rowBill ι ι α) :=
  local_rectangles h ha (radian_sq Q) (radian_weight Q)

omit [DecidableEq ι] [Fintype ι] [∀ i, NeZero (N i)] in
theorem radian_even (Q : ι → Arc) (he : ∀ v, F (-v) = F v) (p : Wind N) :
    readFee (fun y => F (inRadians Q y)) (-p) = readFee (fun y => F (inRadians Q y)) p := by
  change F (radianMap N Q (-p)) = _
  rw [map_neg,he]; rfl

theorem all_turns {I : Type} [DecidableEq I] [Fintype I] {F : (I → ℝ) → ℝ}
    (h : ∀ x i, F (x+Pi.single i (2*Real.pi)) = F x) (u : I → ℝ) (z : I → ℤ) :
    F (fun i => u i - z i * (2*Real.pi)) = F u := by
  have hp (i : I) : Function.Periodic F (Pi.single i (2*Real.pi)) := fun w => h w i
  have he (S : Finset I) : F (u - ∑ i ∈ S, z i • Pi.single i (2*Real.pi)) = F u := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      rw [sum_insert hi,add_comm,← sub_sub,((hp i).zsmul (z i)).sub_eq,ih]
  refine Eq.trans (congrArg F ?_) (he univ)
  funext i
  rw [Pi.sub_apply,Finset.sum_apply,sum_eq_single i]
  · simp [zsmul_eq_mul]
  · intro j _ hj
    simp [Pi.single_eq_of_ne (Ne.symm hj)]
  simp

theorem radian_periodic (Q : ι → Arc) (hp : ∀ x i, F (x+Pi.single i (2*π)) = F x) :
    repeats Q (fun y => F (inRadians Q y)) := by
  intro y z
  refine Eq.trans (congrArg F ?_) (all_turns hp (inRadians Q y) (fun e => z e.2 e.1))
  funext e
  rw [inRadians,inRadians,translateField,Solis.period,add_div,← mul_assoc,
    mul_div_cancel_right₀ _ (Q e.2).positive.ne']
  ring

end Exciton.Boreas.Vortex
