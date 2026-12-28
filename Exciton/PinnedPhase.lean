module

public import Exciton.AxialCost

/-! Pin both endpoints of a test current by subtracting its local coboundary and a constant. -/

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

def ExactPatch (G : Links T ι) (δ : ι → ℝ) (n : ℕ) :=
  ∀ s : Finset T, s.card < n → ∃ w : T → ℝ, ∀ i, G.l i ∈ s → w (G.l i) - w (G.r i) = δ i

omit [Fintype ι] [DecidableEq ι] [Fintype T] in
theorem pin (h : ExactPatch G δ (2*L+1)) (i : ι) (hs : s.card < 2*L) :
    ∃ z : T → ℂ, z (G.l i) = 0 ∧ z (G.r i) = 0 ∧
      ∀ j, G.l j ∈ s → z (G.l j) - z (G.r j) = (prune G δ i j : ℂ) := by
  obtain ⟨w,hw⟩ := h (insert (G.l i) s)
    (lt_of_le_of_lt (card_insert_le ..) (by omega))
  let v (a : T) : ℝ := w a - w (G.r i) - δ i * (if G.l i = a then 1 else 0)
  refine ⟨fun a => v a,?_,?_,?_⟩
  · simp [v,hw i (mem_insert_self ..)]
  · simp [v,G.proper i]
  intro j hj
  simp only [v,prune,jumpAt,← Complex.ofReal_sub,← hw j (mem_insert_of_mem hj)]
  congr 1
  ring

omit [Fintype ι] [DecidableEq ι] in
theorem grounded_jab (h : D.Generator G V D.localQ) (he : ExactPatch G δ (2*L+1))
    (i : ι) (ζ : ℂ) :
    D.Grounded G (prune G δ i) (ζ • jab G V D.localQ δ i) L := by
  intro s hs
  obtain ⟨z,hl,hr,hz⟩ := pin he i hs
  refine ⟨z,?_,hz⟩
  intro a
  by_cases ha : a ∈ G.ends i
  · have he : z a = 0 := by
      simp only [Links.ends,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact hl
      exact hr
    rw [he,zero_smul]
    exact Commute.zero_left _
  have hc := D.q_q a (G.l i)
  have hv := h.remote i a ha
  exact (((((hc.mul_right hv).sub_right (hv.mul_right hc)).smul_right _).smul_right _).smul_left _)

end Layout


end Embed

end Exciton
