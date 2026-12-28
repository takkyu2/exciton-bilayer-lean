module

public import Exciton.BookMarks

/-! A spatially exact field has zero summed response on each component. -/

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

omit [DecidableEq ι] in
theorem Generator.balance {D : Layout T Z U} (h : D.Generator G V Λ)
    (hA : 𝒜 ⊆ ℰ)
    (hM : ∀ a ∈ slit (reach (root o) (loop G) ℰ) 0, Commute (z a • Λ a) M)
    (hδ : ∀ i, G.l i ∈ (reach (root o) (loop G) ℰ).image Prod.snd →
      z (G.l i) - z (G.r i) = (δ i : ℂ)) (τ t : ℝ) :
    ∑ p ∈ reach (root o) (loop G) ℰ, D.response G V (jab G V Λ δ) M τ t p 𝒜 = 0 := by
  let S := reach (root o) (loop G) ℰ
  have hh := (h.stitch hA hM).gauge τ t (play G V (mask 𝒜))
  unfold response
  rw [← map_sum]
  refine Eq.trans (congrArg _ ?_) hh
  ext1 j
  rw [poke_sum,play,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul,bridge,h.curl]
  by_cases ha : feed G (fun a => mask 𝒜 (j,a)) i = 0
  · rw [ha,zero_smul,zero_smul]
  obtain ⟨hl,hr⟩ := slit_edge hA o ha
  simp only [hl,hr]
  by_cases hs : (j,G.l i) ∈ S
  · rw [ite_eq_left hs,ite_eq_left hs,ite_eq_left hs,hδ i (mem_image_of_mem Prod.snd hs)]
    rfl
  rw [ite_eq_right hs,ite_eq_right hs,ite_eq_right hs,sub_zero,zero_smul]

end Layout


end Embed

end Exciton
