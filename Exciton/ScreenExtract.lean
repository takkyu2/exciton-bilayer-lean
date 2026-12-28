module

public import Exciton.ScreenTag

/-! Project the charge difference before extracting the integer Fourier coefficient of the mean number. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Embed.Layout

open Embed Cold Weak Virtual Magnet Circuit Thermal Ribbon Expansion
open scoped ComplexOrder ComplexConjugate MatrixOrder
variable {T ι Z R : Type} [Fintype T] [Fintype ι] [Fintype Z] [Fintype R]
    [DecidableEq T] [DecidableEq ι] [DecidableEq Z] {d : ℕ} {U γ b t β x ε C ρ : ℝ}
    {G : Links T ι} {g : Net Z R} {α : R → ι} {θ : R → ℝ} {δ ϕ : ι → ℝ}
    {V : ι → Mat (Fock Z)} {s r : Finset T} {F I J B : Finset ι}
    {M N : Mat (Fock Z)} {R₀ : ℝ}
variable (D : Layout T Z U)
open Defect Coupled
variable {m n l : ℕ} {ξ z : ℂ}

theorem both_sums {k p : ℕ} (hk : k < n) (hp : p < n) (hl : k < l) (hm : m < l) (z : ℂ) :
    ∑ i : Fin l, ∑ j : Fin n, monomial m (z+mesh l i*Complex.I) (mesh n j) k p =
      (n:ℂ)*l * (if (k,p)=(m,m) then 1 else 0) := by
  simp only [imbalance_sum hk hp]
  by_cases h : k = p
  · subst p
    have he (i : Fin l) :
        Complex.exp ((z+mesh l i*Complex.I)*((k:ℂ)-m)) =
          Complex.exp (z*(k-m)) * wave i ((k:ℝ)-m) := by
      rw [wave,Complex.ofReal_sub,Complex.ofReal_natCast,Complex.ofReal_natCast,
        ← Complex.exp_add]
      congr 1
      ring
    simp only [he,ite_true,← mul_sum,wave_sum hm hl]
    by_cases he' : k=m <;> simp [he']
  have he : (k,p) ≠ (m,m) := fun h₁ => h ((Prod.mk.inj h₁).1.trans (Prod.mk.inj h₁).2.symm)
  simp [h,he]

theorem source_extract (hn : Fintype.card Z < n) (hl : Fintype.card Z < l) (hm : m < l)
    (z : ℂ) :
    ∑ i : Fin l, ∑ j : Fin n, tagged Z m (z+mesh l i*Complex.I) (mesh n j) =
      ((n:ℂ)*l) • sectionAt Z m m := by
  ext x y
  by_cases h : x = y
  · subst y
    simp only [Matrix.sum_apply,tag_entries,diagonal_apply_eq,Matrix.smul_apply,sectionAt,
      smul_eq_mul,counts]
    exact both_sums ((card_le_univ _).trans_lt hn) ((card_le_univ _).trans_lt hn)
      ((card_le_univ _).trans_lt hl) hm z
  simp [tag_entries,Matrix.sum_apply,sectionAt,h]

end Embed.Layout

end Exciton
