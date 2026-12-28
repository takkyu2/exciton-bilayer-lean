module

public import Exciton.PatchDensity

/-! Real amplitude changes on individual inter-island bonds. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Embed

open Cold Weak Virtual Magnet Circuit
open scoped ComplexOrder ComplexConjugate MatrixOrder
variable {T ι Z R : Type} [Fintype T] [Fintype ι] [Fintype Z] [Fintype R]
    [DecidableEq T] [DecidableEq ι] [DecidableEq Z] {d : ℕ} {U γ b t β : ℝ}
variable {π : Z → T} {G : Links T ι} {g : Net Z R} {a : T} {i j : ι}
    {α : R → ι} {r : R} {θ : R → ℝ} {S : Mat (Finset Z)} {W : Mat (Fock Z)}

namespace Layout
variable (D : Layout T Z U)
variable {c : T}
variable {s : Finset T}
variable {M N : Mat (Fock Z)} {H H' : Mat D.Config}
variable {δ ϕ : ι → ℝ}
open Defect
variable {m k : ℕ} {ν η : ℝ}
variable {w x : ℝ} {V : ι → Mat (Fock Z)}
variable {K : ℕ}
variable {L p n : ℕ} {y : ℝ}

open Thermal
variable {u v τ : ℝ}
variable {C : ℝ}

variable {l l' : R → ℝ}

def dial (g : Net Z R) (l : R → ℝ) : Net Z R :=
  ⟨g.dst,g.src,fun r => l r * g.amp r⟩

omit [Fintype R] [DecidableEq Z] [DecidableEq ι] [Fintype ι] [Fintype T] [Fintype Z] in
theorem dial_route (hr : Routed π G g α) (l : R → ℝ) : Routed π G (dial g l) α := hr

omit [Fintype Z] [DecidableEq Z] [Fintype ι] in
theorem dial_bound (hw : Bound α g b) (hl : ∀ r, |l r| ≤ 3) :
    Bound α (dial g l) (3*b) := by
  intro i
  have hr := sum_le_sum (s := univ.filter fun e => α e = i) (fun r _ =>
    mul_le_mul_of_nonneg_right (hl r) (abs_nonneg (g.amp r)))
  simp only [dial,abs_mul]
  rw [← Finset.mul_sum] at hr
  linarith [hw i]

omit [Fintype R] in
theorem dial_link (g : Net Z R) (l θ : R → ℝ) (r : R) :
    link (dial g l) θ r = l r • link g θ r := by
  simp only [link,dial,singleLink,weight,Complex.ofReal_mul,mul_assoc,← Complex.coe_smul,
    mul_smul,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,smul_neg,smul_add]

omit [Fintype ι] in
theorem dial_one (α : R → ι) (g : Net Z R) (l θ : R → ℝ) (r : R)
    (hi : i ≠ α r) (hl : ∀ e ≠ r, l' e = l e) :
    bundle α (dial g l') θ i = bundle α (dial g l) θ i := by
  apply sum_congr rfl
  intro e he
  have hn : e ≠ r := by rintro rfl; exact hi (mem_filter.mp he).2.symm
  rw [dial_link,dial_link,hl e hn]

omit [DecidableEq T] in
theorem dial_difference (α : R → ι) (g : Net Z R) (l l' θ : R → ℝ) (β t : ℝ) :
    D.thermal (bundle α (dial g l') θ) β t - D.thermal (bundle α (dial g l) θ) β t =
      ∑ r, (l' r - l r) • ((-β*t) • link g θ r) := by
  have he (z) : ∑ i, bundle α (dial g z) θ i = ∑ r, z r • link g θ r := by
    simp only [bundle,dial_link]
    exact sum_fiberwise _ _ _
  rw [thermal,thermal,bare,bare,← smul_sub,add_sub_add_left_eq_sub,← smul_sub,he,he,
    ← sum_sub_distrib,smul_smul,Finset.smul_sum]
  apply sum_congr rfl
  intro r _
  rw [← sub_smul,smul_comm]

end Layout

end Embed

end Exciton
