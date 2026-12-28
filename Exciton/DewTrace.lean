module

public import Exciton.DewPath

/-! Cauchy bounds with no particle-number restriction and with arbitrary insertions on the marked set. -/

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

open Ribbon
variable {J F I B : Finset ι} {g' : Net Z R}

open Expansion
variable {ρ : ℝ} {Y : Finset ι}


variable {ε : ℝ} {c₀ : ℕ} {Ω : Finset ι}

variable (h : Parts D.total (D.pairH G) (D.pairP G) V G.near (2*d) γ b)
variable {z : ι → ℂ} {R₀ : ℝ}

def partialTest (G : Links T ι) (V : ι → Mat (Fock Z)) (F : Finset ι) (β t : ℝ)
    (M N : Mat (Fock Z)) (I : Finset ι) :=
  meanTrace (N * exp (D.dropOutside G V F I β t + M))

include h

theorem dew_trace (hv : D.Anchored G V F) (hG : G.Degree d) (hp : Packed G.near J)
    (hd : Disjoint B J) (hg : D.uniform γ) (hβ : 0 ≤ β) (hj : J ⊆ F) (hb : B ⊆ F)
    (hs : Small γ b C t d) (hm : Overlay D.label d M R₀)
    (hρ : 1 < ρ) (ht : ρ*|t| ≤ focusRadius d γ b) (N : Mat (Fock Z)) :
    ‖mixed (fun I => D.partialTest G V F β t M N (B ∪ (J \ I))) J‖ ≤
      ‖N‖ * Real.exp (2*J.card + F.card*(β*t^2*localLoss d γ b C) + R₀) * (2/ρ)^J.card := by
  let f (z : ι → ℂ) :=
    meanTrace (N * actBy (-(D.rotorSum h J t z)) (exp (D.orchard h J B F β t M z)))
  have hf : Along f := by
    intro x i
    have ht := (D.rotor_diff h J t x i).neg
    have hg := D.orchard_diff h J B F β t M x i
    refine Differentiable.div_const ?_ _
    apply (traceLinearMap (Fock Z) ℂ ℂ).toContinuousLinearMap.differentiable.comp
    exact Differentiable.const_mul (((diff_exp.comp ht).mul (diff_exp.comp hg)).mul
      (diff_exp.comp ht.neg)) _
  have hh (z : ι → ℂ) (hz : ∀ i ∈ J, ‖z i‖ ≤ ρ) :
      ‖f z‖ ≤ ‖N‖ * Real.exp (2*J.card + F.card*(β*t^2*localLoss d γ b C) + R₀) := by
    have ht' := (le_mul_of_one_le_left (abs_nonneg t) hρ.le).trans ht
    have hz' (i) (hi : i ∈ J) := (mul_le_mul_of_nonneg_right (hz i hi) (abs_nonneg t)).trans ht
    exact (mean_bound _).trans ((norm_mul_le ..).trans
      (mul_le_mul_of_nonneg_left (D.orchard_norm h hv hG hp hd hg ht' hβ hz' hj hb hs hm) (norm_nonneg _)))
  have hi := mixed_disk hf hρ J 0 (by simp) (fun z hz _ => hh z hz)
  have heq := mixed_congr (I:=J) (f:=fun S => f (mask S + 0))
    (g:=fun S => D.partialTest G V F β t M N (B ∪ (J \ S))) (by
      intro I hi
      simp only [add_zero,f,D.orchard_mask h hv hp hd hj hi,← act_exp,act_back,partialTest])
  rwa [heq] at hi

end Layout

end Embed

end Exciton
