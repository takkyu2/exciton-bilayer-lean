module

public import Exciton.CoveMass

/-! Charge displacements separately for nearby packets, then for the terminal field. -/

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

structure Outlook (A : ι → ℝ) (a : ι) (x y : Point N) (n : ℕ) (r₀ : Wind N → ℝ)
    (F₁ F₂ : ℕ → Finset (Point N)) (X : Finset (Point N)) : Prop where
  rings : Rings X x y F₁ F₂
  hd : Fintype.card ι = 2
  hb : broad N
  ha : rad n ≤ N a
  coeff : Coeff A
  amp : Beacon (weight (twinWeight F₁ F₂ n)) (Boreas.gain 0 n) (n+1) r₀

variable (hr : Outlook A a x y n r₀ F₁ F₂ X)
include hr

theorem Outlook.one (ho : distance o x < gap (clock k) ∨ distance o y < gap (clock k))
    (hp : Light o (clock k) (limit k) p) (hτ : τ = none → p = 0) (w : Wind N) :
    r₀ (w + whole A N p) ≤ exp (shiftRate k τ)*r₀ w := by
  rcases τ with _|b
  · simp [hτ rfl,shiftRate,bias]
  have hu := hr.rings.near_dual hr.coeff hr.ha hp (limit_small k) ho
  exact (hr.amp.near _ _ hu w).trans (mul_le_mul_of_nonneg_right (step_price k) (hr.amp.nn _))

theorem Outlook.all_near (g : Waves A a c₀ d₀ V) (ho : ∀ i, nearRow c₀ d₀ x y i)
    (hv : ∀ i, V i none = 0) (σ : I → Label) (w : Wind N) :
    r₀ (whole A N (Bath.total V σ + w)) ≤
      exp (∑ i, shiftRate (d₀ i) (σ i)) * r₀ (whole A N w) := by
  classical
  unfold Bath.total
  induction (univ : Finset I) using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hp := g.light i (σ i) none
    rw [hv,sub_zero] at hp
    rw [sum_insert hi,sum_insert hi,add_assoc,add_comm (V i (σ i)),map_add,exp_add,mul_assoc]
    exact (hr.one (ho i) hp (τ:=σ i) (fun he => by rw [he,hv]) _).trans
      (mul_le_mul_of_nonneg_left ih (exp_pos _).le)

theorem Outlook.turn (v : ι → ℝ) :
    r₀ (flat N v) ≤ exp (1+‖flat N v‖^2/32)*r₀ 0 := by
  have hh := hr.amp.turn 0 (flat N v)
  rw [zero_add] at hh
  refine hh.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (hr.amp.nn _))
  unfold electricRate
  linarith only [hr.rings.flat hr.hd hr.hb hr.ha v,sq_nonneg (‖flat N v‖-1),
    norm_nonneg (flat N v)]

theorem Outlook.terminal (T : Tail L J) (Λ : ℝ) (z : J × (ι → ℤ)) :
    let q := whole A N (lattice A Λ (T.field A Λ) z)
    r₀ q ≤ exp (T.tiltFee n z.1 - T.fee z.1 + 1 + ‖q‖^2/32)*r₀ 0 := by
  classical
  intro q
  by_cases hj : z.1 = T.base
  · simp only [q,lattice,hj,Tail.tiltFee,ite_true,add_zero,sub_self,zero_add,
      T.field_base,winding,flat_whole]
    exact hr.turn _
  refine (hr.amp.high _).trans (hr.amp.low.trans
    (mul_le_mul_of_nonneg_right ?_ (hr.amp.nn 0)))
  have ht : upkeep ≤ exp 1 :=
    (by norm_num [upkeep] : upkeep ≤ 2).trans (by simpa using two_pow_exp 1)
  apply (pow_le_pow_left₀ upkeep_pos.le ht (n+1)).trans
  rw [← exp_nat_mul,exp_le_exp,Tail.tiltFee,ite_eq_right hj]
  push_cast
  linarith only [sq_nonneg ‖q‖]

end Exciton.Boreas.Vortex
