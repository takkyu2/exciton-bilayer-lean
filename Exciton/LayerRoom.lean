module

public import Exciton.WallLimit

/-! Choose layer length and a positive charge penalty before the lattice or its volume. -/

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

open Topology

def Room (p K d : ℕ) (γ b τ C ν t : ℝ) : Prop :=
  0 < τ ∧ radius (Cascade.span d) ≤ Real.exp (τ*(γ/2)) ∧
  Small γ (inflation b ((radius (Cascade.span d))^2) (τ*(γ/2))) C t d ∧
  τ * excess K (ν+2*ν) γ C t ≤ Expansion.cost (Cascade.span d) ∧
  |t| ≤ weakRadius p K γ b d ∧ slopePart p K d γ b t < ν

def width (K d : ℕ) (τ : ℝ) :=
  Expansion.cost (Cascade.span d)/(1+τ*(12*K+1))

theorem layer_room (p K d : ℕ) (hg : 0 < γ) (hb : 0 ≤ b) :
    ∃ τ C ν u : ℝ, 0 < ν ∧ 0 < u ∧ ∀ t : ℝ, |t| ≤ u → Room p K d γ b τ C ν t := by
  let L := Cascade.span d
  let τ := 2*radius L/γ
  have hr : 1 < radius L := radius_gt _
  have ht : 0 < τ := div_pos (mul_pos (by norm_num) (zero_lt_one.trans hr)) hg
  let b' := inflation b ((radius L)^2) (τ*(γ/2))
  have hb' : 0 ≤ b' := by unfold b' inflation; positivity
  let C := strength γ b' d
  let ν := width K d τ
  have hc := cost_pos L
  have hn : 0 < ν := by
    change 0 < Expansion.cost L / (1+τ*(12*K+1))
    positivity
  have he : τ * excess K (ν+2*ν) γ C 0 < Expansion.cost L := by
    have heq : ν * (1+τ*(12*K+1)) = Expansion.cost L :=
      div_mul_cancel₀ _ (by positivity)
    simp only [excess,toll,mul_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,add_zero]
    linarith only [heq,hn,mul_pos ht hn]
  have hf : slopePart p K d γ b 0 < ν := by simpa [slopePart,toll] using hn
  have ha : Continuous fun t : ℝ => τ * excess K (ν+2*ν) γ C t := by
    unfold excess toll
    fun_prop
  have hs : Continuous (slopePart p K d γ b) := by
    unfold slopePart toll
    fun_prop
  have hz : ∀ᶠ t : ℝ in 𝓝 0, Room p K d γ b τ C ν t := by
    filter_upwards [ha.continuousAt.eventually (gt_mem_nhds he),
      hs.continuousAt.eventually (gt_mem_nhds hf),
      Metric.ball_mem_nhds 0 (weakRadius_pos p K hg hb' d),
      Metric.ball_mem_nhds 0 (weakRadius_pos p K hg hb d)] with t h₁ h₂ h₃ h₄
    rw [Metric.mem_ball,Real.dist_eq,sub_zero] at h₃ h₄
    refine ⟨ht,?_,(count_window hg hb' h₃.le le_rfl).1,le_of_lt h₁,h₄.le,h₂⟩
    have hi : τ*(γ/2) = radius L := by unfold τ; field_simp
    rw [hi]
    exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  obtain ⟨u,hu,hu'⟩ := Metric.mem_nhds_iff.mp hz
  refine ⟨τ,C,ν,u/2,hn,half_pos hu,fun t h => hu' ?_⟩
  rw [Metric.mem_ball,Real.dist_eq,sub_zero]
  linarith

end Layout

end Embed

end Exciton
