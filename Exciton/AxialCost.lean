module

public import Exciton.PointSlope

/-! The physical curvature is a sum of pruned responses. The energy shift cancels. -/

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

theorem flux_packet (G : Links T ι) (α : R → ι) (g : Net Z R)
    (δ : ι → ℝ) (β t : ℝ) (m : ℕ) :
    (D.fluxBook (sectionAt Z m m) β t G (bundle α g 0) δ 0).re =
      D.packet α g 0 m β t := by
  rw [fluxBook,viewAt,D.rotate_zero,Matrix.trace_mul_comm]
  rfl

theorem curvature_total (hr : Routed D.label G g α) (ha : D.RouteAngle G α g θ δ)
    (hm : m ≤ Fintype.card Z) (hβ : 0 < β) (t : ℝ) :
    curvature (D.assemble g t) m U β (D.twist θ) (D.twist θ) =
      -t * (∑ i, D.pointSlope β t m G (bundle α g 0) δ i).re /
        D.packet α g 0 m β t := by
  let f := fun s : ℝ => (D.fluxBook (sectionAt Z m m) β t G (bundle α g 0) δ s).re
  let a := D.amperage β t m G (bundle α g 0) δ
  have hf (s) : HasDerivAt f (a s) s := D.first_flux ..
  have he (s) : f s = Real.exp (β * D.offset) * Exciton.Z (D.assemble g t) m U β
      (s • D.twist θ) (s • D.twist θ) := D.flux_eq hr.proper ha _ _ _ _
  have hp (s) : 0 < f s := (he s).symm ▸
    mul_pos (Real.exp_pos _) (Z_pos _ hm ..)
  have h0 : a 0 = 0 := by
    have hv : f ∘ Neg.neg = f := by
      funext s
      simp only [Function.comp_def,he,neg_smul,Z_even (D.proper hr.proper t)]
    have hh := (hf (-0)).comp 0 (hasDerivAt_id' (0:ℝ)).neg
    change HasDerivAt (f ∘ Neg.neg) _ _ at hh
    rw [hv,neg_zero] at hh
    linarith [hh.unique (hf 0)]
  have hd : deriv (fun s : ℝ => free (D.assemble g t) m U β
      (s • D.twist θ) (s • D.twist θ)) = fun s => -(a s / f s) / β := by
    have hx : (fun s : ℝ => free (D.assemble g t) m U β
        (s • D.twist θ) (s • D.twist θ)) =
        fun s => -(Real.log (f s) - β * D.offset) / β := by
      funext s
      rw [he,Real.log_mul (Real.exp_pos _).ne' (Z_pos _ hm ..).ne',Real.log_exp,
        add_sub_cancel_left]
      rfl
    rw [hx]
    funext s
    exact ((((hf s).log (hp s).ne').sub_const _).neg.div_const β).deriv
  have hh := D.second_flux (D.charge_generator hr) δ β t m
  have hv := ((hh.div (hf 0) (hp 0).ne').neg.div_const β).deriv
  change deriv (fun s => -(a s / f s) / β) 0 =
    -((β*t*(∑ i, D.pointSlope β t m G (bundle α g 0) δ i).re*f 0 - a 0*a 0)/(f 0)^2) / β at hv
  rw [curvature,hd,hv,h0,zero_mul,sub_zero,← D.flux_packet G α g δ β t m]
  change _ = _ / f 0
  have := hp 0
  field_simp

end Layout


end Embed

end Exciton
