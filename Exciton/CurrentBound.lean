module

public import Exciton.OneCurrent

/-! A uniform response bound for locally exact twists, with arbitrary canonical spectators. -/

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

def Grounded (G : Links T ι) (δ : ι → ℝ) (M : Mat (Fock Z)) (L : ℕ) :=
  ∀ s : Finset T, s.card < 2*L → ∃ z : T → ℂ, (∀ a, Commute (z a • D.localQ a) M) ∧
    ∀ i, G.l i ∈ s → z (G.l i) - z (G.r i) = (δ i : ℂ)

theorem beam_bound [Nonempty T] (hr : Routed D.label G g α) (hd : G.Degree d)
    (hb : 0 ≤ b) (hw : Bound α g b) (hg : D.uniform γ)
    (hK : ∀ a, Fintype.card (D.piece a).X ≤ K)
    (hm : D.margin m p) (ho : SpanOK p K d (span (d+1)) n γ b (tipCap (span (d+1)) K b) t τ)
    (hδ : ∀ i, |δ i| ≤ 2) (hW : ‖W‖ ≤ 1)
    (h0 : D.Grounded G δ W L) :
    ‖D.beam (W * sectionAt Z m m) (n*τ) t (∑ i, bundle α g 0 i)
      (∑ i, jab G (bundle α g 0) D.localQ δ i)‖ ≤
        72 * Fintype.card T * (27 * D.packet α g 0 m (n*τ) t) / 2 ^ L := by
  rw [← D.response_sum]
  have hz : 0 ≤ D.packet α g 0 m (n*τ) t :=
    mass_ge (section_cut ..) (D.thermal_adj (bundle_adj α g 0) _ _)
  apply loop_bound hd (by positivity)
    (D.response_control hr hd hb hw hg hK hm ho hδ hW)
    (fun _ _ hn => D.response_dead hn)
  · intro E o _ hn A hA
    let S := (reach (root o) (loop G) E).image Prod.snd
    obtain ⟨z,hc,he⟩ := h0 S (lt_of_le_of_lt card_image_le hn)
    exact (D.charge_generator hr).balance hA (fun a _ =>
      (hc a).mul_right ((D.q_section a m m).smul_left _)) he τ t
  intro E o hn A hA
  exact (D.spin_generator hr).isolated hA hn _ _ _ _

omit [DecidableEq T] in
theorem beam_scale (M Y J : Mat (Fock Z)) (β t : ℝ) (x : ℂ) :
    D.beam (x • M) β t Y J = x * D.beam M β t Y J := by
  have h := D.beam_line (x • M) β t Y J
  simp only [viewAt,Matrix.smul_mul,trace_smul,smul_eq_mul] at h
  exact h.unique ((D.beam_line M β t Y J).const_mul x)

end Layout


end Embed

end Exciton
