module

public import Exciton.PinnedPhase

/-! Total physical curvature, exponentially small under an exactness hypothesis on short patches. -/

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

theorem pruned_bound [Nonempty T] (hr : Routed D.label G g α) (hd : G.Degree d)
    (hb : 0 ≤ b) (hw : Bound α g b) (hg : D.uniform γ)
    (hK : ∀ a, Fintype.card (D.piece a).X ≤ K)
    (hm : D.margin m p) (ho : SpanOK p K d (span (d+1)) n γ b (tipCap (span (d+1)) K b) t τ)
    (hδ : ∀ i, |δ i| ≤ 1) (he : ExactPatch G δ (2*L+1)) (i : ι) :
    ‖D.pointSlope (n*τ) t m G (bundle α g 0) δ i‖ ≤
      (8*K*b+1) * (72 * Fintype.card T * (27 * D.packet α g 0 m (n*τ) t) / 2 ^ L) := by
  let r := 8*K*b+1
  have hp : 0 < r := by unfold r; positivity
  let ζ := ((r:ℂ))⁻¹
  have hz : ‖ζ‖ = r⁻¹ := by simp [ζ,Real.norm_of_nonneg hp.le]
  have hv : ‖ζ • jab G (bundle α g 0) D.localQ δ i‖ ≤ 1 := by
    rw [norm_smul,hz,inv_mul_le_iff₀ hp,mul_one]
    exact (D.jab_bound hK (bundle_norm hw 0 i) ((hδ i).trans (by norm_num))).trans
      (le_add_of_nonneg_right zero_le_one)
  have ha := D.beam_bound hr hd hb hw hg hK hm ho (prune_bound hδ G i) hv
    (D.grounded_jab (D.charge_generator hr) he i ζ)
  rwa [Matrix.smul_mul,D.beam_scale,norm_mul,hz,inv_mul_le_iff₀ hp] at ha

theorem axial_bound [Nonempty T] (hr : Routed D.label G g α) (hd : G.Degree d)
    (hb : 0 ≤ b) (hw : Bound α g b) (hg : D.uniform γ)
    (hK : ∀ a, Fintype.card (D.piece a).X ≤ K)
    (hm : D.margin m p) (ho : SpanOK p K d (span (d+1)) n γ b (tipCap (span (d+1)) K b) t τ)
    (hδ : ∀ i, |δ i| ≤ 1) (he : ExactPatch G δ (2*L+1))
    (ha : D.RouteAngle G α g θ δ) (hm' : m ≤ Fintype.card Z) :
    |curvature (D.assemble g t) m U (n*τ) (D.twist θ) (D.twist θ)| ≤
      |t| * Fintype.card ι * (8*K*b+1) * (1944 * Fintype.card T) / 2 ^ L := by
  have hβ : 0 < (n:ℝ)*τ := by
    obtain ⟨k,hk,h⟩ := ho.2.1
    have : 0 < n := by omega
    have := ho.1
    positivity
  let Zₘ := D.packet α g 0 m (n*τ) t
  have hZ : 0 < Zₘ := by
    unfold Zₘ
    rw [D.packet_eq hr.proper]
    exact mul_pos (Real.exp_pos _) (Z_pos _ hm' ..)
  rw [D.curvature_total hr ha hm' hβ,abs_div,abs_of_pos hZ,abs_mul,abs_neg,div_le_iff₀ hZ]
  refine (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans
    ((norm_sum_le ..).trans (sum_le_sum fun i _ =>
      D.pruned_bound hr hd hb hw hg hK hm ho hδ he i))) (abs_nonneg _)).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  unfold Zₘ
  ring

end Layout


end Embed

end Exciton
