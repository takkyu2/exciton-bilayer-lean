module

public import Exciton.VortTensor

/-! An exact finite marking of one cosine bond, with the entropy charged to its activity. -/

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

structure Arc where
  scale : ℝ
  step : ℝ
  size : ℕ
  depth : ℝ
  data : Scale scale step size depth

namespace Arc

variable (q : Arc)

abbrev Tone := Option (↥(core q.size) × Bool)

def reverseTone : q.Tone → q.Tone
  | none => none
  | some (m,b) => some (m,!b)

@[simp] theorem reverse_twice (c : q.Tone) : q.reverseTone (q.reverseTone c) = c := by
  rcases c with _|⟨m,b⟩ <;> simp [reverseTone]

def sign : Equiv.Perm q.Tone :=
  ⟨q.reverseTone,q.reverseTone,q.reverse_twice,q.reverse_twice⟩

def freq : q.Tone → ℕ
  | none => 0
  | some _ => 1

def coeffAt : q.Tone → ℝ
  | none => 1
  | some (m,_) => exp (activity q.scale q.step q.size m.val)

def shift : q.Tone → ℝ
  | none => 0
  | some (m,b) => if b then -offset q.scale q.step m.val else offset q.scale q.step m.val

theorem freq_zero (c : q.Tone) (h : q.freq c = 0) : c = none := by
  cases c <;> simp_all [freq]

theorem pos (c : q.Tone) : 0 < q.coeffAt c := by
  rcases c with _|⟨m,b⟩ <;> simp [coeffAt,exp_pos]

theorem symm (c : q.Tone) : q.coeffAt (q.sign c) = q.coeffAt c := by
  rcases c with _|⟨m,b⟩ <;> rfl

theorem odd (c : q.Tone) : q.shift (q.sign c) = -q.shift c := by
  rcases c with _|⟨m,_|_⟩ <;> simp [sign,reverseTone,shift]

theorem limit (h : Solis.period q.scale ≤ R) (c : q.Tone) : |q.shift c| ≤ R := by
  have hp := q.data.fine.period_two
  rcases c with _|⟨m,b⟩
  · rw [shift,abs_zero]; linarith
  have he := q.data.mesh.offset_nn m.property
  have hu := Solis.offset_le q.scale q.step m.val
  cases b <;> simp [shift,abs_of_nonneg he] <;> linarith

theorem share (hd : D ≤ 3*q.depth/4) (m : ↥(core q.size)) :
    exp (activity q.scale q.step q.size m.val) * exp D ≤ (q.size:ℝ)⁻¹ := by
  have hn : 0 < (q.size:ℝ) := by exact_mod_cast q.data.mesh.num
  rw [← exp_add,← exp_log (inv_pos.mpr hn),log_inv,exp_le_exp]
  linarith only [hd,q.data.price m.property,sq_nonneg (offset q.scale q.step m.val)]

theorem budget (hd : D ≤ 3*q.depth/4) :
    ∑ c, q.coeffAt c * exp (D*q.freq c) ≤ 3 := by
  have hn : 0 < (q.size:ℝ) := by exact_mod_cast q.data.mesh.num
  rw [Fintype.sum_option,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,coeffAt,freq,Nat.cast_zero,mul_zero,exp_zero,Nat.cast_one,mul_one]
  have hc : (Fintype.card ↥(core q.size):ℝ) ≤ q.size := by
    exact_mod_cast (show Fintype.card ↥(core q.size) ≤ q.size by
      rw [Fintype.card_coe]; exact (card_erase_le ..).trans (card_range _).le)
  have he : ∑ m : ↥(core q.size), exp (activity q.scale q.step q.size m.val) * exp D ≤ 1 := by
    refine (sum_le_sum (fun m _ => q.share hd m)).trans ?_
    rw [sum_const,card_univ,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hc (inv_nonneg.mpr hn.le)).trans (mul_inv_cancel₀ hn.ne').le
  rw [sum_add_distrib]
  linarith only [he]

end Arc

end Exciton.Boreas.Vortex
