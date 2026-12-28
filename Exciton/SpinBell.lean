module

public import Exciton.BookMarks

/-! A spin rotation of a connected component acts on a marked lowering generator. -/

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

omit [DecidableEq ι] [Fintype ι] in
theorem Generator.on_link {D : Layout T Z U} (h : D.Generator G V Λ)
    (hA : 𝒜 ⊆ ℰ) (o : Fin n × T) (ha : feed G (fun a => mask 𝒜 (j₀,a)) i ≠ 0) :
    bracket (bridge Λ 1 (reach (root o) (loop G) ℰ) j₀.succ) (V i) = 0 := by
  obtain ⟨hl,hr⟩ := slit_edge hA o ha
  rw [bridge,h.curl]
  simp only [hl,hr,Pi.one_apply,sub_self,zero_smul]

omit [DecidableEq ι] in
theorem Generator.on_play {D : Layout T Z U} (h : D.Generator G V Λ)
    (hA : 𝒜 ⊆ ℰ) (o : Fin n × T) (j : Fin n) :
    Commute (bridge Λ 1 (reach (root o) (loop G) ℰ) j.succ) (play G V (mask 𝒜) j) := by
  apply Commute.sum_right
  intro i _
  by_cases ha : feed G (fun a => mask 𝒜 (j,a)) i = 0
  · rw [ha,zero_smul]
    exact Commute.zero_right _
  exact (show Commute _ _ from sub_eq_zero.mp (h.on_link hA o ha)).smul_right _

theorem bridge_spin (𝒟 : Finset (Fin n × T)) (j : Fin n) (a : T) (ha : a ∈ slit 𝒟 j.succ) :
    bracket (bridge D.raiser 1 𝒟 j.succ) (D.raiser a)ᴴ = D.localQ a := by
  rw [bridge,Virtual.opposite,map_sum,← sum_neg_distrib]
  simp only [Pi.one_apply,one_smul,← Virtual.opposite _ (D.raiser a)ᴴ,D.raiser_pair]
  rw [sum_ite_eq,ite_eq_left ha]

end Layout


end Embed

end Exciton
