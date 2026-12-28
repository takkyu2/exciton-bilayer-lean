module

public import Exciton.VortMass

/-! Operation prices are absorbed by vortex energy and the discount for marked sites. -/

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
    {u : Point N → ι → ℝ}

theorem Good.total (h : Good B n D R P) (hd : Fintype.card ι ≤ 3)
    (hb : 32 ≤ B) (he : realizes b P.val.1 univ) :
    P.fee + D*P.tags + n + 1024 ≤
      10^14*((B:ℝ)+1) * P.mass + 10^14*cost b univ := by
  have hu := h.history.charge hd hb h.sparse h.close he
  change (P.paid:ℝ)/1027^3 + n + 1025 ≤ _ + 968*cost b univ at hu
  have hm : (0:ℝ) ≤ P.mass := by positivity
  linarith only [hu,h.price,cost_nn b univ,hm,Nat.cast_nonneg (α:=ℝ) n,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) B) hm]

theorem Good.fee_le (h : Good B n D R P) (hd : Fintype.card ι ≤ 3)
    (hb : 32 ≤ B) (he : realizes b P.val.1 univ)
    (ht : 10^14*((B:ℝ)+1) ≤ D) :
    P.fee + n + 1024 ≤ 10^17*((B:ℝ)+1) * cost b univ := by
  have hu := h.total hd hb he
  have hc : (P.mass:ℝ) ≤ 144 * cost b univ + P.tags := by
    rw [h.exact_mass,Nat.cast_add]
    exact add_le_add_left (mag_bound he hd) _
  have hx := mul_le_mul_of_nonneg_left hc (show (0:ℝ) ≤ (B:ℝ)+1 by positivity)
  linarith only [hu,hx,mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℝ) P.tags),
    cost_nn b univ,mul_nonneg (Nat.cast_nonneg (α:=ℝ) B) (cost_nn b univ)]

end Exciton.Boreas.Vortex
