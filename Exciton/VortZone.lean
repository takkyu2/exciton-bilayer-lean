module

public import Exciton.VortGap

/-! A second lifted group may pass through a previous integration ball provided its curl and marks do not. -/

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

variable {c : ι → ℝ} {v : ι → ℤ}

theorem Good.zone_lift (h : Good B n D R P) (he : realizes b P.val.1 univ)
    (hd : ∀ y ∈ P.sites, r+1 < distance o y) (A : ι → ℝ) (Λ : ℝ) :
    lift A Λ b P.val.2 ∈ zone A (ball o r) := by
  intro x hx
  have hh := mem_ball.mp hx
  have hn : x ∉ P.sites := fun h => by have := hd x h; omega
  have ht (i : ι) : x + Torus.unit N i ∉ P.sites := fun h => by
    have := hd _ h
    have := along o x i
    omega
  have h₀ := h.marks x hn
  have h₁ (i) := h.marks _ (ht i)
  constructor
  · intro i j
    have hc := he x (mem_univ _) i j
    rw [h.cover x hn,Pi.zero_apply,Pi.zero_apply,Int.cast_zero,rcurl,sub_eq_zero] at hc
    simp only [fd,mainCol,lift,col_pack,Sum.elim_inl,h₀,h₁,Pi.zero_apply,add_zero,
      ← mul_sub]
    unfold fd at hc
    rw [hc]
    ring
  rintro (j|j) i <;> simp [fd,lift,h₀,h₁]

theorem flat_admissible {I : Type} (A : ι → ℝ) (c : I → Point N) (d : I → ℕ)
    (v : ι → ℝ) : Admissible A c d (flat N v) :=
  fun _ _ _ => flat_closed ..

theorem broad_uniform (hd : 2 ≤ Fintype.card ι) (k : ℕ) [NeZero k]
    (hn : ∀ i, N i = k) : broad N := by
  intro i
  rw [card_point,hn i]
  simp only [hn,prod_const,card_univ]
  exact Nat.pow_le_pow_right (NeZero.pos _) hd

theorem flat_norm (N : ι → ℕ) [∀ i, NeZero (N i)] (c : ι → ℝ) :
    ‖flat N c‖^2 = (Fintype.card (Point N):ℝ) * ∑ i, (c i)^2 := by
  rw [wind_norm]
  simp only [Fintype.sum_sum_type,flat,col_pack,Sum.elim_inl,Sum.elim_inr,
    zero_pow (by decide : 2 ≠ 0),sum_const_zero,add_zero,sum_const,nsmul_eq_mul,card_univ]

end Exciton.Boreas.Vortex
