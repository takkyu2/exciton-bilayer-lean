module

public import Exciton.VortReserve

/-! A volume-independent estimate on the lift including all markEdges. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}

variable {B k : ℕ} {D R Λ : ℝ} {A : ι → ℝ} {P : Packet N}
variable {b : Edges N} {u : Point N → ι → ℝ}


def markEdges (u : Point N → ι → ℝ) : Edges N := fun i x => u x i

omit [DecidableEq ι] [∀ i, NeZero (N i)] in
theorem lift_pair (h : Coeff A) (Λ : ℝ) (b : Edges N) (u : Point N → ι → ℝ)
    (i : ι) (x : Point N) :
    (A i*Λ*b i x + u x i)^2 + (u x i / 8)^2 ≤
    200000000*Λ^2*(b i x)^2 + 3*(markEdges u i x)^2 := by
  have he := pow_le_pow_left₀ (zero_le_one.trans (h.lo i)) (h.hi i) 2
  unfold markEdges
  nlinarith only [sq_nonneg (A i*Λ*b i x - u x i),sq_nonneg (u x i),
    mul_le_mul_of_nonneg_right he (sq_nonneg (Λ*b i x))]

theorem lift_size (h : Coeff A) (Λ : ℝ) (b : Edges N) (u : Point N → ι → ℝ) :
    ‖lift A Λ b u‖^2 ≤
    200000000*Λ^2*cost b univ + 3*cost (markEdges u) univ := by
  rw [wind_norm]
  simp only [Fintype.sum_sum_type,lift,col_pack,Sum.elim_inl,Sum.elim_inr,
    zero_pow (by decide : 2 ≠ 0),sum_const_zero,add_zero,cost,strength,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun x _ => sum_le_sum fun i _ => lift_pair h Λ b u i x

theorem Good.mark_cost (h : Good B n D R P) (hd : Fintype.card ι ≤ 3) {T : ℝ}
    (ht : R ≤ T) : cost (markEdges P.val.2) univ ≤ P.mass * (3*T^2) := by
  have he (i x) (hx : x ∉ P.sites) : markEdges P.val.2 i x = 0 := by rw [markEdges,h.marks x hx]; rfl
  refine (cost_support hd he (fun i x => (h.size x i).trans ht)).trans ?_
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h.history.card) (by positivity)

theorem Good.held (h : Good B n D R P) (hd : Coeff A) (hb : 2100000 ≤ B)
    (hr : P.ready B n) (ho : o ∈ P.sites) (he : ∀ i, boxed o (10*2^(3*n)) (b i))
    (Λ : ℝ) : Held o (rad (110*generation n)) (lift A Λ b P.val.2) := by
  intro x hx k
  have hh := hold_radius (hb.trans hr.1.1)
  have hz (i : ι) : b i x = 0 := (he i).ball hd.dim (by omega)
  have hn : x ∉ P.sites := fun he => by
    have ht := mem_ball.mp (h.radius hd.dim hb hr ho he)
    omega
  rcases k with i|i|i <;> simp [lift,hz,h.marks x hn]

end Exciton.Boreas.Vortex
