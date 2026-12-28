module

public import Exciton.TwinWindow

/-! Local and support-based estimates for sums of absolute edge differences. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas
set_option backward.isDefEq.respectTransparency false

open Torus Glaze
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s h m n : ℕ} {A : ι → ℝ} {u v : Point N → ℝ}

variable {p q w : Wind N} {k : Slot ι} {S T : Finset (Point N)}
    {X Y Z : Wind N →ₗ[ℝ] Wind N} {l b : List (Wind N)}

variable {F : ℕ → Finset (Point N)} {α β γ : ℝ} {a : ι}

variable {I : Type} [Fintype I] {c : I → Point N} {π₀ : Point N → Point N}
    {Y₀ : Set (Point N)} {j₀ i₀ : I}

open Real
variable {c₀ : Point N} {f : Point N → ℝ} {G : ℕ → Finset (Point N)}

variable [DecidableEq I] {T₀ : Type} {V : I → T₀ → Wind N}
    {F₀ : I → ℕ → Finset (Point N)} {u₀ : I → Point N → ℝ}

variable {Z₁ Z₂ : Set (Point N × ℕ)} {t₀ : List (Wind N)}



variable {x₀ y₀ : Point N} {W : Finset (Point N)} {k₀ : ℕ}

variable {e d : ℕ} {τ : ℝ} {P : Wind N → ℂ}

variable {C : ℝ}
open Vortex

omit [∀ i, NeZero (N i)] in
theorem sum_edges (hc : Coeff A) (i : ι) (S : Finset (Point N)) (u : Point N → ℝ) :
    (∑ z ∈ S, |fd u i z|)^2 ≤ S.card * part S (grad A u) := by
  have hs := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun z => |fd u i z|)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,sq_abs] at hs
  apply hs.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine sum_le_sum fun z _ => le_trans ?_ (col_le _ z (.inl i))
  change _ ≤ (mainCol (grad A u) i z)^2
  rw [main_grad,mul_pow]
  exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (hc.lo i))

def panel2 (n : ℕ) (x : Point N) := (window2 N n).image (·+x)

omit [∀ i, NeZero (N i)] in
theorem panel2_card (hd : Fintype.card ι = 2) (hn : ∀ i, rad n ≤ N i) (x : Point N) :
    ((panel2 n x).card:ℝ) = (rad n:ℝ)^2 := by
  rw [panel2,card_image_of_injective _ (add_left_injective x),window2_card hd hn]

omit [∀ i, NeZero (N i)] in
theorem read2_slope (hc : Coeff A) (hn : 0 ≤ C) (z : Point N) (i : ι)
    (ht : ∀ z ∉ S, fd u i z = 0)
    (hs : ((panel2 n z ∩ S).card : ℝ) * part (panel2 n z ∩ S) (grad A u) ≤ (rad n * C)^2) :
    |fd (read2 n u) i z| ≤ C / rad n := by
  have hr := rad_pos n
  have he : fd (read2 n u) i z =
      (∑ x ∈ panel2 n z, fd u i x) / (rad n:ℝ)^2 := by
    rw [panel2,sum_image (add_left_injective z).injOn]
    simp only [fd,read2,← sub_div,sum_sub_distrib,add_assoc]
  rw [he,abs_div,abs_of_pos (by positivity : (0:ℝ) < (rad n:ℝ)^2)]
  apply (div_le_iff₀ (by positivity)).mpr
  rw [show C/rad n*(rad n:ℝ)^2 = rad n*C by field_simp]
  rw [← sum_subset (show panel2 n z ∩ S ⊆ panel2 n z from inter_subset_left) (by
    intro w hw hv
    exact ht w (fun ht => hv (mem_inter.mpr ⟨hw,ht⟩)))]
  exact (abs_sum_le_sum_abs ..).trans (le_of_sq_le_sq ((sum_edges hc i _ u).trans hs)
    (by positivity))

end Exciton.Boreas
