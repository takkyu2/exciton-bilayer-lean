module

public import Exciton.VortPrice

/-! The constant field of a full winding and the origin of its shifted integer lattice. -/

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

def flat (N : ι → ℕ) (c : ι → ℝ) : Wind N :=
  pack fun _ => Sum.elim c (fun _ => 0)

def winding (A : ι → ℝ) (N : ι → ℕ) (Λ : ℝ) (v : ι → ℤ) : Wind N :=
  flat N fun i => A i * Λ * (v i:ℝ) / N i

def origin (A : ι → ℝ) (Λ : ℝ) (p : Wind N) (i : ι) :=
  (∑ x, first p x i) / (Fintype.card (Point N):ℝ) * N i / (A i * Λ)

section
omit [DecidableEq ι] [∀ i, NeZero (N i)] [Fintype ι]

theorem flat_first (N : ι → ℕ) (c : ι → ℝ) (x : Point N) (i : ι) :
    first (flat N c) x i = c i := rfl

theorem flat_zero (N : ι → ℕ) : flat N 0 = 0 := by
  apply wind_ext
  rintro (i|i) x <;> rfl

theorem winding_zero (A : ι → ℝ) (N : ι → ℕ) (Λ : ℝ) : winding A N Λ 0 = 0 := by
  rw [winding,show (fun i => A i * Λ * ((0 : ι → ℤ) i:ℝ) / N i) = 0 by ext; simp,flat_zero]

theorem flat_add (N : ι → ℕ) (c d : ι → ℝ) : flat N (c+d) = flat N c + flat N d := by
  apply wind_ext
  rintro (i|i) x
  · rfl
  exact (zero_add _).symm

end

omit [∀ i, NeZero (N i)] [Fintype ι] in
theorem flat_closed (c : ι → ℝ) (x : Point N) : ClosedAt A (flat N c) x := by
  simp [ClosedAt,fd,mainCol,col,flat,pack]

theorem flat_whole (A : ι → ℝ) (N : ι → ℕ) [∀ i, NeZero (N i)] (c : ι → ℝ) :
    whole A N (flat N c) = flat N c :=
  whole_fix fun _ => by simp [divg,bd,mainCol,col,flat,pack]

theorem add_winding (A : ι → ℝ) (Λ : ℝ) (p : Wind N) (v : ι → ℤ) :
    whole A N (p + winding A N Λ v) = whole A N p + winding A N Λ v := by
  rw [map_add,winding,flat_whole]

theorem recover_winding (h : Coeff A) (hΛ : 0 < Λ) (p : Wind N) (v : ι → ℤ)
    (x : Point N) (i j : ι) :
    rcurl (recover A Λ (whole A N (p + winding A N Λ v))) x i j =
      rcurl (recover A Λ p) x i j := by
  rw [recover_whole h hΛ]
  simp only [rcurl,fd,recover,physical,first,mainCol,other,col_add,winding,flat,col_pack]
  ring

theorem origin_zero (A : ι → ℝ) (N : ι → ℕ) [∀ i, NeZero (N i)] (Λ : ℝ) :
    origin (N:=N) A Λ 0 = 0 := by
  funext i
  simp [origin,first,mainCol]

theorem origin_move (h : Coeff A) (hΛ : 0 < Λ) (p : Wind N) (v : ι → ℤ) (i : ι) :
    origin A Λ (p + winding A N Λ v) i = origin A Λ p i + (v i:ℝ) := by
  have h₁ : 0 < (N i : ℝ) := by exact_mod_cast NeZero.pos (N i)
  have h₂ : 0 < (Fintype.card (Point N):ℝ) := by exact_mod_cast Fintype.card_pos
  have h₃ := zero_lt_one.trans_le (h.lo i)
  simp only [origin,first,mainCol,col_add,winding,flat,col_pack,Sum.elim_inl,sum_add_distrib,
    sum_const,card_univ,nsmul_eq_mul]
  field_simp

end Exciton.Boreas.Vortex
