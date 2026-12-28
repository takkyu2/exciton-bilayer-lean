module

public import Exciton.CanonicalTrial

/-! A local band transition changes both total counts exactly even in the presence of remote defects. -/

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

omit [Fintype T] [DecidableEq T] in
theorem size_adj (a : T) (s : Bool) : (D.sizeAt a s).IsHermitian := by
  rw [IsHermitian,sizeAt,← ship_adj,species_diag,diagonal_conjTranspose]
  congr 2
  funext x
  simp

omit [Fintype T] [DecidableEq T] in
theorem unit_size (a : T) (i j : D.Spin a) (s : Bool) :
    D.unit a i j * D.sizeAt a s = (j.val:ℂ) • D.unit a i j := by
  simpa only [conjTranspose_mul,conjTranspose_smul,star_natCast,D.unit_star,(D.size_adj a s).eq]
    using congrArg Matrix.conjTranspose (D.size_unit a j i s)

theorem move_species (a : T) (i j : D.Spin a) (s : Bool) :
    species (Magnet.mass Z) s * D.unit a i j + (j.val:ℂ) • D.unit a i j =
      D.unit a i j * species (Magnet.mass Z) s + (i.val:ℂ) • D.unit a i j := by
  have hc : Commute (D.unit a i j) (∑ c ∈ univ.erase a, D.sizeAt c s) :=
    Commute.sum_right _ _ _ fun c he =>
      D.remote_size (mem_erase.mp he).1.symm (atom (D.piece a).positive i j) s
  rw [← D.sizes,← sum_erase_add _ _ (mem_univ a),Matrix.add_mul,Matrix.mul_add,
    hc.eq,D.size_unit,D.unit_size,add_right_comm]

theorem reach_full {a : T} (i j : D.Spin a) (he : m+i.val = k+j.val) :
    sectionAt Z k k * (D.unit a i j * sectionAt Z m m) = D.unit a i j * sectionAt Z m m := by
  ext v w
  rw [sectionAt,sectionAt,diagonal_mul,mul_diagonal]
  by_cases hs : counts w = (m,m)
  · rw [ite_eq_left hs,mul_one]
    by_cases hz : D.unit a i j v w = 0
    · simp [hz]
    have hh (s : Bool) : kind s v = k := by
      have hl : kind s w = m := by
        obtain ⟨hl,hr⟩ := Prod.mk.inj hs
        simp [kind,hl,hr]
      have ht := congrArg (fun M => M v w) (D.move_species a i j s)
      simp only [species_diag,Matrix.add_apply,diagonal_mul,mul_diagonal,Matrix.smul_apply,
        smul_eq_mul,hl,mul_comm (D.unit a i j v w),← add_mul] at ht
      have hc : kind s v + j.val = m + i.val := by exact_mod_cast mul_right_cancel₀ hz ht
      omega
    rw [ite_eq_left (show counts v = (k,k) from Prod.ext (hh false) (hh true)),one_mul]
  simp [hs]

end Layout

end Embed

end Exciton
