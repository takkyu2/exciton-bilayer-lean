module

public import Exciton.VortBond

/-! Combine distinct cosine scales on the axes into the site marking. -/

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

abbrev Tones (Q : ι → Arc) := ∀ i, (Q i).Tone

def gain (Q : ι → Arc) (s : Tones Q) := ∏ i, (Q i).coeffAt (s i)
def marks (Q : ι → Arc) (s : Tones Q) := ∑ i, (Q i).freq (s i)
def markValues (Q : ι → Arc) (s : Tones Q) := fun i => (Q i).shift (s i)

structure Tuning (Q : ι → Arc) (A : ι → ℝ) (D R Λ : ℝ) : Prop where
  dim : Fintype.card ι ≤ 3
  step : ∀ i, Solis.period (Q i).scale = A i * Λ
  high : ∀ i, Solis.period (Q i).scale ≤ R
  deep : ∀ i, D ≤ 3*(Q i).depth/4

variable (h : Tuning Q A D R Λ)
include h in
theorem Tuning.budget :
    ∑ s, gain Q s * exp (D*marks Q s) ≤ 27 := by
  let f := fun i (c : (Q i).Tone) => (Q i).coeffAt c * exp (D*(Q i).freq c)
  have he (s : Tones Q) : gain Q s * exp (D*marks Q s) = ∏ i, f i (s i) := by
    rw [gain,marks,Nat.cast_sum,mul_sum,Real.exp_sum,← prod_mul_distrib]
  simp_rw [he]
  rw [← Fintype.prod_sum f]
  refine (prod_le_prod₀ (g:=fun _ => (3:ℝ)) (fun i _ => sum_nonneg fun c _ =>
    (mul_pos ((Q i).pos _) (exp_pos _)).le) (fun i _ => (Q i).budget (h.deep i))).trans ?_
  rw [prod_const,card_univ]
  exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) h.dim).trans (by norm_num)

def Tuning.ink (h : Tuning Q A D R Λ) : Ink ι (Tones Q) D R where
  blank := fun _ => none
  turn := Equiv.piCongrRight (fun i => (Q i).sign)
  tags := marks Q
  weight := gain Q
  write := markValues Q
  fixed := rfl
  pos _ := prod_pos fun i _ => (Q i).pos _
  unit := by simp [gain,Arc.coeffAt]
  even _ := prod_congr rfl fun i _ => (Q i).symm _
  zero := rfl
  odd _ := funext fun i => (Q i).odd _
  cap s i := (Q i).limit (h.high i) (s i)
  count s he := funext fun i => (Q i).freq_zero _ ((sum_eq_zero_iff_of_nonneg
    (fun _ _ => Nat.zero_le _)).mp he i (mem_univ i))
  budget := h.budget

abbrev Choices (N : ι → ℕ) (Q : ι → Arc) := ∀ (_ : Point N) (i : ι), (Q i).Tone × ℤ

def sortChoices (N : ι → ℕ) (Q : ι → Arc) :
    (Lines N × Coloring N (Tones Q)) ≃ Choices N Q where
  toFun u x i := (u.2 x i,u.1 i x)
  invFun a := (fun i x => (a x i).2,fun x i => (a x i).1)
  left_inv _ := rfl
  right_inv _ := rfl

def gaussianField (Q : ι → Arc) (y : Point N → ι → ℝ) :=
  ∏ x, ∏ i, train (Q i).scale (Q i).step (Q i).size (y x i)

def gaussianTerm (Q : ι → Arc) (y : Point N → ι → ℝ) (a : Choices N Q) :=
  ∏ x, ∏ i, (Q i).bond (y x i) (a x i)

theorem has_field (Q : ι → Arc) (y : Point N → ι → ℝ) :
    HasSum (gaussianTerm Q y) (gaussianField Q y) :=
  tensor_nonneg (fun x (a : ∀ i, (Q i).Tone × ℤ) => ∏ i, (Q i).bond (y x i) (a i))
    (fun _ _ => prod_nonneg fun i _ => ((Q i).bond_pos _ _).le)
    (fun x => tensor_nonneg (fun i => (Q i).bond (y x i))
      (fun i _ => ((Q i).bond_pos _ _).le) (fun i => (Q i).has_bond _))

end Exciton.Boreas.Vortex
