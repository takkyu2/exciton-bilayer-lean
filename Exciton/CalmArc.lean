module

public import Exciton.CalmTrial
public import Exciton.CounterUpper

/-! A positive fraction of each angle mesh gives a trial entropy per cell of at most log T. -/

@[expose] public section
noncomputable section
open Finset Matrix
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {P N : ι → ℕ}
    [∀ i, NeZero (P i)] [∀ i, NeZero (N i)]
variable {K ρ : ι → ℝ} {ε : ℝ} {L : ℕ} {W : (Point N → ℝ) → ℝ}

variable {B T : ℕ} [NeZero B] [NeZero T] {H : ℝ}

def arcEntry (T : ℕ) [NeZero T] (f : Point N → Fin B) (o : Point N) : Fin (B*T) :=
  ⟨(f o).val,(f o).isLt.trans_le (Nat.le_mul_of_pos_right B (NeZero.pos T))⟩

omit [DecidableEq ι] [Fintype ι] [∀ i, NeZero (N i)] [NeZero B] in
theorem arc_injective (T : ℕ) [NeZero T] :
    Function.Injective (arcEntry (N:=N) (B:=B) T) := by
  intro f g he
  exact funext fun o => Fin.ext (congrArg (@Fin.val (B*T)) (congrFun he o))

omit [DecidableEq ι] [Fintype ι] [∀ i, NeZero (N i)] in
theorem arc_bounds (T : ℕ) [NeZero T] (f : Point N → Fin B) (o : Point N) :
    gridAngle (B*T) (arcEntry T f) o ∈ Set.Icc 0 (2*Real.pi/T) := by
  have hb : 0 < (B:ℝ) := by exact_mod_cast NeZero.pos B
  have ht : 0 < (T:ℝ) := by exact_mod_cast NeZero.pos T
  have hv : ((arcEntry T f o).val:ℝ) ≤ B := by exact_mod_cast (f o).isLt.le
  rw [gridAngle,Nat.cast_mul]
  refine ⟨by positivity,?_⟩
  apply (mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ 2*Real.pi/((B:ℝ)*T))).trans
  exact le_of_eq (by field_simp)

theorem small_arc_cost (P : ι → ℕ) (T : ℕ) [NeZero T] (hK : ∀ i, 0 ≤ K i)
    (hH : ∑ i, K i ≤ H) (f : Point N → Fin B) :
    spinCost P K 0 (gridAngle (B*T) (arcEntry T f)) ≤
      Fintype.card (Point N) * (H * (2*Real.pi/T)^2) := by
  let θ := gridAngle (B*T) (arcEntry T f)
  have ha (o u : Point N) : 1 - Real.cos (θ o - θ u) ≤ (2*Real.pi/T)^2 := by
    have h₁ : θ o ∈ Set.Icc 0 (2*Real.pi/T) := arc_bounds T f o
    have h₂ : θ u ∈ Set.Icc 0 (2*Real.pi/T) := arc_bounds T f u
    have hb : |θ o - θ u| ≤ 2*Real.pi/T := abs_le.mpr
      ⟨by linarith [h₁.1,h₂.2],by linarith [h₂.1,h₁.2]⟩
    apply ((le_abs_self _).trans (Embed.Layout.cosine_step _)).trans
    rw [← sq_abs (θ o - θ u)]
    exact pow_le_pow_left₀ (abs_nonneg _) hb _
  simp only [spinCost,Pi.zero_apply,mul_zero,sub_zero]
  apply (sum_le_sum (g:=fun _ => H * (2*Real.pi/T)^2) ?_).trans
  · rw [sum_const,card_univ,nsmul_eq_mul]
  intro o _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hH (sq_nonneg _))
  rw [sum_mul]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ha _ _) (hK i)

end Torus

end Exciton
