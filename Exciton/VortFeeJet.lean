module

public import Exciton.VortPhysical
public import Exciton.VortDiag

/-! Uniform Hessian estimate for the exact cosine correction in the lifted coordinates. -/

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

variable {W : (Point N → ι → ℝ) → ℝ} {c : ι → ℝ}

def Arc.fee (q : Arc) := correction q.scale q.step q.size

theorem Arc.smooth (q : Arc) : ContDiff ℝ 2 q.fee := by
  have h₁ : ContDiff ℝ 1 (deriv q.fee) := by
    rw [show (1 : WithTop ℕ∞) = 0+1 by simp,contDiff_succ_iff_deriv]
    exact ⟨fun t => (q.data.fine.global t).1.slope.differentiableAt,
      fun h => by simp at h,contDiff_zero.mpr q.data.fine.smooth⟩
  rw [show (2 : WithTop ℕ∞) = 1+1 by norm_num,contDiff_succ_iff_deriv]
  exact ⟨fun t => (q.data.fine.global t).1.val.differentiableAt,fun h => by simp at h,h₁⟩

def feeOnWind (Q : ι → Arc) (p : Wind N) := arcFee Q (physical p)

theorem fee_form (Q : ι → Arc) (p : Wind N) :
    feeOnWind Q p = ∑ e : Edge N, (Q e.2).fee (physicalMap N p e) := by
  rw [Fintype.sum_prod_type]; rfl

theorem fee_smooth (Q : ι → Arc) : ContDiff ℝ 2 (feeOnWind (N:=N) Q) := by
  have h₁ := (physicalMap N).toContinuousLinearMap.contDiff (n:=2)
  simp_rw [show feeOnWind (N:=N) Q = _ from funext (fee_form Q)]
  exact ContDiff.sum fun e _ => (Q e.2).smooth.comp
    ((contDiff_apply ℝ (fun _ : Edge N => ℝ) e).comp h₁)

theorem fee_even (Q : ι → Arc) (p : Wind N) : feeOnWind Q (-p) = feeOnWind Q p := by
  rw [fee_form,fee_form,map_neg]
  exact sum_congr rfl fun e _ => (Q e.2).data.mesh.even _

theorem fee_rectangles (ha : 0 ≤ α) (hh : ∀ i, 8/(Q i).depth ≤ α) :
    Rectangles (feeOnWind (N:=N) Q) (65*α) := by
  let f (e : Edge N) := (Q e.2).fee
  have hb : Knots.FlatBound (fun v => ∑ e, f e (v e)) (onDiag (Edge N) α) :=
    diag_flat f (fun e => deriv (f e)) (fun e => deriv (deriv (f e)))
      (fun e t => ((Q e.2).data.fine.global t).1)
      (fun e t => ((Q e.2).data.curve_bound t).trans (hh e.2))
  rw [show feeOnWind (N:=N) Q = _ from funext (fee_form Q)]
  refine physical_rectangles hb (diag_schur _ ha) ha ?_
  intro w _ i j
  by_cases he : i = j
  · subst j; exact le_rfl
  simp [onDiag,he]

theorem fee_mild (ha : 0 < α) (hh : ∀ i, 8/(Q i).depth ≤ α) :
    MildField (feeOnWind (N:=N) Q) (65*α) :=
  (fee_rectangles ha.le hh).mild (fee_smooth Q) (by positivity)

end Exciton.Boreas.Vortex
