module

public import Exciton.PatchDensity
public import Exciton.Rate

/-! A local perturbation bound at the full spectral minimum including an arbitrary number field. -/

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

open Filter

def taxed (V : ι → Mat (Fock Z)) (t : ℝ) (f : ℝ → ℝ → ℝ) :=
  D.bare V t - Thermal.source Z f

omit [DecidableEq T] [DecidableEq ι] in
theorem taxed_self (hv : ∀ i, (V i).IsHermitian) (t : ℝ) (f : ℝ → ℝ → ℝ) :
    (D.taxed V t f).IsHermitian := (D.bare_adj hv t).sub (source_adj ..)

def floorAt (α : R → ι) (g : Net Z R) (t : ℝ) (f : ℝ → ℝ → ℝ) :=
  bottom (D.taxed_self (bundle_adj α g 0) t f)

def excess (K : ℕ) (ν γ C t : ℝ) := 4*K*ν + toll γ C t

omit [Fintype T] [DecidableEq T] [Fintype Z] in
theorem scale_field (f : ℝ → ℝ → ℝ) (β : ℝ) :
    Thermal.source Z (fun x y => β * f x y) = β • Thermal.source Z f := by
  ext i j
  by_cases he : i = j <;> simp [Thermal.source,Defect.levels,Complex.real_smul,he]

theorem scale_shift (hf : BoundedShift f ν) (he : 0 ≤ β) :
    BoundedShift (fun x y => β * f x y) (β*ν) := by
  intro x y z w
  rw [← mul_sub,abs_mul,abs_of_nonneg he,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf ..) he

omit [DecidableEq T] [DecidableEq ι] in
theorem taxed_time (V : ι → Mat (Fock Z)) (β t : ℝ) (f : ℝ → ℝ → ℝ) :
    (-β) • D.taxed V t f = D.thermal V β t + Thermal.source Z (fun x y => β*f x y) := by
  rw [taxed,thermal,smul_sub,scale_field,neg_smul β (Thermal.source Z f),sub_neg_eq_add]

theorem high_time (hr : Routed D.label G g α)
    (hd : G.Degree d) (hb : 0 ≤ b) (hv : ∀ i, ‖V i‖ ≤ b)
    (hz : ∀ a i, a ∈ G.ends i → D.P a * V i * D.P a = 0)
    (hg : D.uniform γ) (h : Small γ b C t d)
    (hK : ∀ a, Fintype.card (D.piece a).X ≤ K)
    (hν : 0 ≤ ν) (hf : BoundedShift f ν)
    (hx : ∀ i ∉ incident G s, V i = bundle α g 0 i)
    (he : 0 ≤ β) :
    (exp ((-β) • (symmPart (D.taxed V t f) - (γ/2) • D.faultsAt s))).trace.re ≤
      ((4:ℝ)^K)^s.card * (Real.exp (β*(s.card*excess K ν γ C t)) *
        Cold.thermal (D.taxed (bundle α g 0) t f) β) := by
  let M := symmPart (D.taxed V t f) - (γ/2) • D.faultsAt s
  have hM : M.IsHermitian := by
    apply IsHermitian.sub (by simp [IsHermitian,symmPart,add_comm])
    refine IsHermitian.smul ?_ (by simp [IsSelfAdjoint])
    exact (Matrix.nonneg_iff_posSemidef.mp (D.faultsAt_ge s)).isHermitian
  have ht' := D.patch_thermal hr 0 hd hb hv hz hg h he hK (mul_nonneg he hν)
    (scale_shift hf he) hx (hM.smul (k:=-β) (by simp [IsSelfAdjoint])) (by
      unfold M
      rw [smul_sub,← symm_real,D.taxed_time,symm_add,symm_self (source_adj ..),
        neg_smul,smul_smul,sub_neg_eq_add])
  refine ht'.trans_eq ?_
  rw [Cold.thermal,D.taxed_time,factor,mul_pow,← Real.exp_nat_mul,← mul_assoc]
  congr 3
  unfold tollPer excess
  ring

end Layout

end Embed

end Exciton
