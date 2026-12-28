module

public import Exciton.VortTuning

/-! Read the products of bond Gaussians as a single Euclidean Gaussian in both coordinates. -/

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

open Glaze
variable {y₀ : Point N → ι → ℝ} {u : Lines N × Coloring N (Tones Q)}

def overlay (y : Point N → ι → ℝ) : Wind N :=
  pack fun x => Sum.elim (y x) (fun _ => 0)

def entryField (Q : ι → Arc) (y : Point N → ι → ℝ)
    (u : Lines N × Coloring N (Tones Q)) : Wind N :=
  pack fun x => Sum.elim (fun i =>
    y x i + (Q i).shift (u.2 x i) + u.1 i x * Solis.period (Q i).scale)
    (Sum.elim (fun i => (Q i).shift (u.2 x i) / 8) (fun _ => 0))

def translateField (Q : ι → Arc) (y : Point N → ι → ℝ) (z : Lines N) :=
  fun x i => y x i + z i x * Solis.period (Q i).scale

omit [DecidableEq ι] [Fintype ι] [∀ i, NeZero (N i)] in
theorem physical_entry (y : Point N → ι → ℝ) (u : Lines N × Coloring N (Tones Q)) :
    physical (entryField Q y u) = translateField Q y u.1 := by
  funext x i
  simp only [physical,first,mainCol,other,entryField,col_pack,Sum.elim_inl,Sum.elim_inr,translateField]
  ring

omit [∀ i, NeZero (N i)] in
theorem Tuning.entry (h : Tuning Q A D R Λ) (y : Point N → ι → ℝ)
    (u : Lines N × Coloring N (Tones Q)) :
    lift A Λ (castLines u.1) (fun x => h.ink.write (u.2 x)) + overlay y = entryField Q y u := by
  apply wind_ext
  rintro (i|i|i) x <;> simp [lift,entryField,overlay,h.step,castLines,Tuning.ink,markValues]
  ring

theorem entry_norm (y : Point N → ι → ℝ) (u : Lines N × Coloring N (Tones Q)) :
    ‖entryField Q y u‖^2 = ∑ x, ∑ i, (((Q i).shift (u.2 x i) / 8)^2 +
      (y x i + (Q i).shift (u.2 x i) + u.1 i x * Solis.period (Q i).scale)^2) := by
  rw [wind_norm]
  refine sum_congr rfl fun x _ => ?_
  simp [Fintype.sum_sum_type,entryField,sum_add_distrib,add_comm]

theorem Tuning.gaussians (h : Tuning Q A D R Λ) (y : Point N → ι → ℝ)
    (u : Lines N × Coloring N (Tones Q)) :
    gaussianTerm Q y (sortChoices N Q u) = h.ink.factor u.2 * exp (-(‖entryField Q y u‖^2)/2) := by
  rw [entry_norm,gaussianTerm,Ink.factor]
  simp only [← sum_neg_distrib,sum_div,Real.exp_sum,← prod_mul_distrib,Tuning.ink,gain]
  refine prod_congr rfl fun x _ => prod_congr rfl fun i _ => ?_
  simp only [Arc.bond,sortChoices,Equiv.coe_fn_mk,gaussian,mul_assoc,← exp_add,neg_add,add_div]

end Exciton.Boreas.Vortex
