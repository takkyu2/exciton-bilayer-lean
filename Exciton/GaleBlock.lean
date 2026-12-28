module

public import Exciton.GaleStride
public import Exciton.VortMean

/-! Forward cubes of scale four and the slope of a local average. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}


variable {A : ι → ℝ} {u v : Point N → ℝ} {C : ℝ}


def block (N : ι → ℕ) (n : ℕ) : Finset (Point N) :=
  univ.image fun z : ι → Fin (4^n) => fun i => ((z i).val : ZMod (N i))

def scoop (n : ℕ) (u : Point N → ℝ) (x : Point N) :=
  (∑ z ∈ block N n, u (z+x)) / ((2:ℝ)^n)^6

omit [∀ i, NeZero (N i)] in
theorem block_card (hd : Fintype.card ι = 3) (hn : ∀ i, 4^n ≤ N i) :
    ((block N n).card:ℝ) = ((2:ℝ)^n)^6 := by
  have hi : Function.Injective (fun z : ι → Fin (4^n) => fun i =>
      ((z i).val : ZMod (N i))) := by
    intro x y he
    funext i
    apply Fin.ext
    simpa only [ZMod.val_natCast_of_lt ((x i).isLt.trans_le (hn i)),
      ZMod.val_natCast_of_lt ((y i).isLt.trans_le (hn i))] using congrArg ZMod.val (congrFun he i)
  rw [block,card_image_of_injective _ hi,card_univ,Fintype.card_fun,Fintype.card_fin,hd]
  push_cast
  rw [show (4:ℝ) = 2^2 by norm_num,pow_right_comm (2:ℝ) 2 n,← pow_mul]

omit [∀ i, NeZero (N i)] in
theorem block_radius (hd : Fintype.card ι = 3) (hx : x ∈ block N n) (y : Point N) :
    distance y (x+y) ≤ 3*4^n := by
  obtain ⟨z,_,rfl⟩ := mem_image.mp hx
  unfold distance
  simp only [Pi.add_apply,add_sub_cancel_right]
  refine le_trans (sum_le_card_nsmul _ _ (4^n) (fun i _ => (rad_cast _).trans (z i).isLt.le)) ?_
  simp [hd]

theorem slice_energy (ha : Coeff A) (hu : ‖grad A u‖ ≤ 1) (X : Finset (Point N)) (x : Point N)
    (i : ι) : ∑ z ∈ X, (fd u i (z+x))^2 ≤ 1 := by
  have hs : ∑ z, (fd u i z)^2 ≤ 1 := by
    refine le_trans (b:=∑ z, sizeAt (grad A u) z) (sum_le_sum fun z _ => ?_) ?_
    · refine le_trans ?_ (col_le (grad A u) z (.inl i))
      change _ ≤ (mainCol (grad A u) i z)^2
      rw [main_grad,mul_pow]
      exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (ha.lo i))
    rw [size_sum]
    nlinarith [norm_nonneg (grad A u)]
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ X) (fun _ _ _ => sq_nonneg _)).trans ?_
  exact (sum_shift x _ (fun z => (fd u i z)^2) (fun _ => rfl)).le.trans hs

theorem scoop_step (hd : Fintype.card ι = 3) (hn : ∀ i, 4^n ≤ N i) (ha : Coeff A)
    (hu : ‖grad A u‖ ≤ 1) (x : Point N) (i : ι) :
    |fd (scoop n u) i x| ≤ 1 / ((2:ℝ)^n)^3 := by
  have hh := sum_mul_sq_le_sq_mul_sq (block N n) (fun _ => (1:ℝ)) (fun z => fd u i (z+x))
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,block_card hd hn] at hh
  have he := hh.trans (mul_le_of_le_one_right (by positivity) (slice_energy ha hu _ x i))
  have h : |∑ z ∈ block N n, fd u i (z+x)| ≤ ((2:ℝ)^n)^3 := by
    rw [← sq_le_sq₀ (abs_nonneg _) (by positivity),sq_abs,← pow_mul]
    exact he
  have eq : fd (scoop n u) i x = (∑ z ∈ block N n, fd u i (z+x))/((2:ℝ)^n)^6 := by
    simp only [fd,scoop,← sub_div,sum_sub_distrib,add_assoc]
  rw [eq,abs_div,abs_of_pos (show 0 < ((2:ℝ)^n)^6 by positivity)]
  calc
    _ ≤ ((2:ℝ)^n)^3 / ((2:ℝ)^n)^6 := by gcongr
    _ = _ := by field_simp

end Exciton.Boreas.Vortex
