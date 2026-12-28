module

public import Exciton.NeutralWindow
public import Exciton.SingleCharge

/-! Restoring the charge bias and interpreting the compressed inequalities as physical sector costs. -/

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

variable {f : ℝ → ℝ → ℝ} {μ : ℝ}

variable {z : T → ℂ} {r₀ : ℝ}

variable {l : ι → ℂ}

open Expansion

variable {q : Finset T}

open Cascade
variable {ℰ 𝒜 𝒟 : Finset (Fin n × T)} {o : Fin n × T} {j₁ j₂ : Fin n}

variable {ψ : Fock Z → ℂ} {E : ℝ}

open Filter
variable {a₀ ξ : ℝ}

omit [DecidableEq T] in
theorem region_bias : D.regionQ univ = Magnet.bias Z := by
  rw [D.q_total,species_diag,species_diag,Magnet.bias,Virtual.mass_diag]
  ext ⟨x,y⟩ ⟨a,b⟩
  by_cases h₁ : x = a <;> by_cases h₂ : y = b <;>
    simp [kind,kroneckerMap_apply,h₁,h₂]

omit [DecidableEq T] in
theorem region_diag :
    D.regionQ univ = Defect.levels (fun x : Fock Z => (x.1.card:ℝ) - x.2.card) := by
  rw [D.q_total,species_diag,species_diag,diagonal_sub]
  simp [Defect.levels,kind]

omit [DecidableEq T] in
theorem tilted_tax (α : R → ι) (g : Net Z R) (t : ℝ) (m : ℕ) (ν μ : ℝ) :
    D.taxed (bundle α g 0) t (taxBoth m ν μ) =
      D.taxed (bundle α g 0) t (taxBoth m ν 0) - μ • D.regionQ univ := by
  rw [taxed,taxed,← sub_add_eq_sub_sub,D.region_diag]
  congr 1
  ext i j
  by_cases hi : i = j <;>
    simp [Thermal.source,Defect.levels,taxBoth,hi,Complex.real_smul]
  ring

omit [DecidableEq T] in
theorem tax_joint (hg : Proper g) (α : R → ι) (t a : ℝ) (f : ℝ → ℝ → ℝ) (n k : ℕ) :
    (D.taxed (bundle α g 0) t f - a • 1).submatrix (Cold.joint n k) (Cold.joint n k) =
      jointH (D.assemble g t) n k U -
        (D.offset + a + U/2*((n:ℝ)-k) + f n k) • 1 := by
  have he : D.bare (bundle α g 0) t = atHalf (D.assemble g t) U - D.offset • 1 := by
    rw [bare,bundle_sum,D.centered hg,D.twist_zero,centeredFlow,neg_zero,atHalf]
  rw [taxed,he,atHalf,← D.region_bias,D.region_diag]
  ext ⟨s,r⟩ ⟨v,w⟩
  by_cases hs : s = v <;> by_cases ht : r = w <;>
    simp [jointH,Cold.joint,Subtype.val_inj,hs,ht,v.property,w.property,Complex.real_smul,
      Thermal.source,Defect.levels]
  ring

omit [DecidableEq T] in
theorem physical_floor (hg : Proper g) (α : R → ι) (t : ℝ) (f : ℝ → ℝ → ℝ)
    (hn : n ≤ Fintype.card Z) (hk : k ≤ Fintype.card Z) :
    D.offset + D.floorAt α g t f + U/2*((n:ℝ)-k) + f n k ≤
      jointEnergy (D.assemble g t) n k U := by
  let _ := fixed_nonempty hn
  let _ := fixed_nonempty hk
  have hh := lowest_psd (D.taxed_self (bundle_adj α g 0) t f)
  exact lower_of_shift _ (by rw [← D.tax_joint hg α t (D.floorAt α g t f) f n k]; exact hh.submatrix _)

end Layout

end Embed

end Exciton
