module

public import Exciton.ChargeLimit
public import Exciton.ControlDeriv

/-! The marked hopping term has the same compression, locality and conservation properties. -/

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

def hit (G : Links T ι) (V J : ι → Mat (Fock Z)) (o : Fin n × T) (ζ : ℂ)
    (F : (Fin n × T) → ℂ) (j : Fin n) (i : ι) :=
  feed G (fun a => F (j,a)) i • (V i + ζ • note G J o j i)

def tip (G : Links T ι) (V : ι → Mat (Fock Z)) (δ : ι → ℝ) (o : Fin n × T)
    (ζ : ℂ) (F : (Fin n × T) → ℂ) := hit G V (jab G V D.localQ δ) o ζ F

omit [Fintype ι] [Fintype T] in
theorem tip_zero (hr : Routed D.label G g α) (ha : a ∈ G.ends i) :
    D.P a * D.tip G (bundle α g 0) δ o ζ F j₀ i * D.P a = 0 := by
  have hz := D.hop_free hr ha 0
  have hc := D.q_proj (G.l i) a
  have he : D.P a * bracket (D.localQ (G.l i)) (bundle α g 0 i) * D.P a = 0 := by
    have he : bracket (D.localQ (G.l i)) (D.P a) = 0 := sub_eq_zero.mpr hc.eq
    have hh := congrArg (bracket (D.localQ (G.l i))) hz
    rw [bracket_mul,bracket_mul,he,Matrix.zero_mul,Matrix.mul_zero,
      zero_add,add_zero,map_zero] at hh
    exact hh
  unfold tip hit note jab
  split <;> simp [Matrix.mul_add,Matrix.add_mul,hz,he]

omit [Fintype ι] [DecidableEq ι] [Fintype T] in
theorem tip_comm (hc : Commute M (D.localQ (G.l i))) (hv : Commute M (V i)) :
    Commute M (D.tip G V δ o ζ F j₀ i) := by
  apply Commute.smul_right
  apply hv.add_right
  apply Commute.smul_right
  unfold note
  split
  · exact ((hc.mul_right hv).sub_right (hv.mul_right hc)).smul_right _
  exact Commute.zero_right _

omit [Fintype ι] [Fintype T] in
theorem tip_keep (m : ℕ) :
    Commute (D.tip G (bundle α g 0) δ o ζ F j₀ i) (numberBlock Z m) := by
  apply Commute.symm
  apply D.tip_comm _ (keep_bundle ..).symm
  rw [numberBlock,← section_equal]
  exact (D.q_section ..).symm

omit [Fintype ι] [Fintype T] in
theorem tip_remote (hr : Routed D.label G g α) (ha : a ∉ G.ends i) :
    Commute (D.P a) (D.tip G (bundle α g 0) δ o ζ F j₀ i) := by
  apply D.tip_comm (D.q_proj _ _).symm
  rw [P,← (D.piece a).ship_proj]
  exact D.remote_bundle hr ha _ _

end Layout


end Embed

end Exciton
