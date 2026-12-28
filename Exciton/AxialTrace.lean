module

public import Exciton.TotalMotion
public import Exciton.TotalCurve

/-! The common-phase partition function in the canonical sector, including its exact energy shift. -/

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

open Ribbon Cascade
variable {M₀ : Mat (Fock Z)} {b' : ℝ}
open Rotation Orbital
variable {Λ : T → Mat (Fock Z)}
variable {ℰ 𝒜 𝒟 : Finset (Fin n × T)} {o : Fin n × T} {j₀ : Fin n}
variable {F : (Fin n × T) → ℂ}
variable {J : ι → Mat (Fock Z)} {ζ : ℂ}
open scoped Kronecker
variable {x₁ x₂ : Z} {u₀ : ℝ}

theorem corner_eq_block (m : ℕ) (M : Mat (Fock Z)) : corner (slot m) M = block m M := by
  ext i j
  simp [corner,Matrix.mul_apply,slot,block,ite_mul,mul_ite]

theorem sector_bias (m : ℕ) : block m (bias Z) = 0 := by
  rw [bias,show ∀ A B : Mat (Fock Z), block m (A-B) = block m A - block m B from
      fun _ _ => rfl,block_kron,block_kron,mass_compress,sub_one,smul_kronecker,
      kronecker_smul,sub_self]

theorem flux_eq (hg : Proper g) (hr : D.RouteAngle G α g θ δ)
    (s t β : ℝ) (m : ℕ) :
    (D.fluxBook (sectionAt Z m m) β t G (bundle α g 0) δ s).re =
      Real.exp (β * D.offset) * Exciton.Z (D.assemble g t) m U β
        (s • D.twist θ) (s • D.twist θ) := by
  let A := D.total + t • D.rotate G (bundle α g 0) δ s
  have hc : Commute A (slot m * (slot m)ᴴ) := (D.keep_total m).add_left (by
    rw [numberBlock,← section_equal]
    exact (D.rotate_keep _ _ _ _ _ _).smul_left _)
  have ht : D.twist (s • θ) = s • D.twist θ := by
    funext i
    cases i <;> simp [twist]
  have he : corner (slot m) A = H (D.assemble g t) m U (s • D.twist θ) (s • D.twist θ) -
      D.offset • 1 := by
    have hi : block m (1 : Mat (Fock Z)) = 1 := by
      rw [← corner_eq_block,corner,Matrix.mul_one,slot_unit]
    have hb (C B : Mat (Fock Z)) : block m (C-B) = block m C - block m B := rfl
    rw [corner_eq_block,show A = _ from D.total_center hg hr s t,ht,hb,hb,block_smul,
      block_smul,sector_bias,smul_zero,sub_zero,hi]
    rfl
  rw [fluxBook,viewAt,section_equal,Matrix.trace_mul_comm,← partial_trace (slot_unit m) hc,
    he,sumHeat,smul_sub,smul_smul,neg_mul,neg_smul (β * _),sub_neg_eq_add,trace_offset]
  rfl

end Layout


end Embed

end Exciton
