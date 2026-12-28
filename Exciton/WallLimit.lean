module

public import Exciton.NeutralWindow

/-! A fixed energy penalty on the two numbers reaches the canonical ground energy. -/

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

def slopePart (p K d : ℕ) (γ b t : ℝ) :=
  ((p:ℝ) + 2*((p:ℝ)*K)*(K+1:ℝ))*2*toll γ (strength γ b d) t

theorem fare_affine (p K d : ℕ) (β γ b t : ℝ) :
    fare p K d β γ b t = fare p K d 0 γ b t + β * slopePart p K d γ b t := by
  unfold fare slopePart moveCost amount
  ring

theorem tax_compare (Z : Type) [DecidableEq Z] (m : ℕ) {x : ℝ} (h : x ≤ β*ν) :
    Thermal.source Z (fun i j => β * taxBoth m ν 0 i j) ≤
      Thermal.source Z (taxBoth m x 0) := by
  rw [Matrix.le_iff,Thermal.source,Thermal.source,Defect.levels,Defect.levels,diagonal_sub]
  refine posSemidef_diagonal_iff.mpr fun i => ?_
  simp only [← Complex.ofReal_sub,taxBoth,zero_mul,zero_sub,mul_neg,← mul_assoc]
  norm_cast
  exact sub_nonneg.mpr (neg_le_neg (mul_le_mul_of_nonneg_right h (by positivity)))

theorem wall_limit [Nonempty T] (hr : Routed D.label G g α) (hd : G.Degree d) (hb : 0 ≤ b) (hw : Bound α g b)
    (hg : D.uniform γ) (hK : ∀ a, Fintype.card (D.piece a).X ≤ K)
    (ht : |t| ≤ weakRadius p K γ b d) (hm : D.margin m p)
    (hs : slopePart p K d γ b t < ν) :
    groundEnergy (D.assemble g t) m U 0 0 - D.offset ≤
      D.floorAt α g t (taxBoth m ν 0) := by
  let _ := fixed_nonempty (D.margin_fits hm)
  let f := taxBoth m ν 0
  have he := rate_le (a:=0) (b:=D.offset)
    (D.taxed_self (bundle_adj α g 0) t f) (H_hermitian (D.assemble g t) m U 0 0)
    (by norm_num : (0:ℝ) < 9) (by
      filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop (winter p K γ),
        eventually_ge_atTop ((fare p K d 0 γ b t + 1)/(ν-slopePart p K d γ b t))] with β hβ hc ha
      rw [mul_zero,Real.exp_zero,one_mul,Cold.thermal,D.taxed_time]
      have h₁ : fare p K d β γ b t + 1 ≤ β*ν := by
        rw [fare_affine]
        rw [div_le_iff₀ (sub_pos.mpr hs)] at ha
        linarith
      have hp := D.soft_cap hr hd hb hw hg hK hβ ht hc hm
      rw [D.packet_eq hr.proper,D.twist_zero,neg_zero] at hp
      exact (trace_order ((D.thermal_adj (bundle_adj α g 0) β t).add (source_adj ..))
        (add_le_add le_rfl (tax_compare Z m h₁))).trans hp)
  rw [sub_zero] at he
  exact he

end Layout

end Embed

end Exciton
