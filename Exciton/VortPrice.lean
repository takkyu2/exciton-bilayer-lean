module

public import Exciton.VortRecover

/-! Pay for marked vortices with the full projected squared norm, uniformly in the winding background. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}


variable {B : ℕ} {D R : ℝ} {P Q S : Packet N}

variable {F G : List (ℕ × Packet N)} {L M : List (Packet N)} {W : List (Packet N) → Prop}

variable {A : ι → ℝ} {Λ : ℝ} {b : ι → Point N → ℝ} {q : Faces N}
    {u : Point N → ι → ℝ} {p w : Wind N}

omit [DecidableEq ι] [∀ i, NeZero (N i)] in
theorem col_le (p : Wind N) (x : Point N) (k : Slot ι) : (col p k x)^2 ≤ sizeAt p x :=
  single_le_sum (f:=fun a => (col p a x)^2) (fun _ _ => sq_nonneg _) (mem_univ k)

omit [DecidableEq ι] [∀ i, NeZero (N i)] in
theorem recover_sq (h : Coeff A) (hΛ : 0 < Λ) (p : Wind N) (x : Point N) (i : ι) :
    Λ^2 * (recover A Λ p i x)^2 ≤ 130 * sizeAt p x := by
  have ha : (first p x i)^2 ≤ sizeAt p x := col_le p x (.inl i)
  have hb : (other p x i)^2 ≤ sizeAt p x := col_le p x (.inr (.inl i))
  have hc : (physical p x i)^2 ≤ 130 * sizeAt p x := by
    unfold physical
    nlinarith only [ha,hb,sq_nonneg (first p x i + 8*other p x i)]
  have hi := zero_lt_one.trans_le (h.lo i)
  rw [recover,div_pow,mul_pow]
  field_simp
  nlinarith only [hc,mul_le_mul_of_nonneg_right (one_le_pow₀ (h.lo i) (n:=2)) (size_nn p x)]

theorem recover_total (h : Coeff A) (hΛ : 0 < Λ) (p : Wind N) :
    Λ^2 * cost (recover A Λ p) univ ≤ 390 * ‖p‖^2 := by
  rw [cost,← size_sum,mul_sum,mul_sum]
  apply sum_le_sum
  intro x _
  rw [strength,mul_sum]
  refine le_trans (sum_le_sum (fun i _ => recover_sq h hΛ p x i)) ?_
  rw [sum_const,nsmul_eq_mul,card_univ]
  have hh : (Fintype.card ι:ℝ) ≤ 3 := by exact_mod_cast h.dim
  linarith only [mul_le_mul_of_nonneg_right hh (size_nn p x)]

theorem Good.projected_fee (g : Good B n D R P) (hb : 32 ≤ B) (h : Coeff A)
    (hΛ : 0 < Λ) (hl : 10^22*((B:ℝ)+1) ≤ Λ^2)
    (ht : 10^14*((B:ℝ)+1) ≤ D) (he : realizes (recover A Λ p) P.val.1 univ) :
    P.fee + n + 1024 ≤ ‖p‖^2 / 64 := by
  have ha := g.fee_le h.dim hb he ht
  have hh := recover_total h hΛ p
  have hx := mul_le_mul_of_nonneg_right hl (cost_nn (recover A Λ p) univ)
  linarith only [ha,hh,hx,sq_nonneg ‖p‖]

end Exciton.Boreas.Vortex
