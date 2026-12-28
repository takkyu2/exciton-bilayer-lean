module

public import Exciton.BridgeEdge

/-! Marked contact variations and their exact sum over an arbitrary space-time set. -/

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

def play (G : Links T ι) (V : ι → Mat (Fock Z)) (F : (Fin n × T) → ℂ)
    (j : Fin n) := ∑ i, feed G (fun a => F (j,a)) i • V i

def jab (G : Links T ι) (V : ι → Mat (Fock Z)) (Λ : T → Mat (Fock Z))
    (δ : ι → ℝ) (i : ι) := (δ i : ℂ) • bracket (Λ (G.l i)) (V i)

def note (G : Links T ι) (J : ι → Mat (Fock Z)) (o : Fin n × T)
    (j : Fin n) (i : ι) := if (j,G.l i) = o then J i else 0

def poke (G : Links T ι) (J : ι → Mat (Fock Z)) (F : (Fin n × T) → ℂ) (o : Fin n × T)
    (j : Fin n) := ∑ i, feed G (fun a => F (j,a)) i • note G J o j i

def response (G : Links T ι) (V J : ι → Mat (Fock Z)) (M : Mat (Fock Z))
    (τ t : ℝ) (o : Fin n × T) (𝒜 : Finset (Fin n × T)) :=
  Ribbon.slope M (D.drape (mask 𝒜)) D.total τ t (play G V (mask 𝒜)) (poke G J (mask 𝒜) o)

variable {J : ι → Mat (Fock Z)}

omit [DecidableEq ι] in
theorem response_dead (ho : o ∉ 𝒜) :
    D.response G V J M τ t o 𝒜 = 0 := by
  have he : poke G J (mask 𝒜) o = 0 := by
    ext1 j
    apply sum_eq_zero
    intro i _
    by_cases hl : (j,G.l i) = o
    · simp [feed,mask,hl,ho]
    simp [note,hl]
  rw [response,he,map_zero]

omit [Fintype Z] [DecidableEq Z] [Fintype T] [DecidableEq ι] in
theorem poke_sum (G : Links T ι) (J : ι → Mat (Fock Z))
    (F : (Fin n × T) → ℂ) (𝒟 : Finset (Fin n × T)) (j : Fin n) :
    (∑ o ∈ 𝒟, poke G J F o) j =
      ∑ i, feed G (fun a => F (j,a)) i • (if (j,G.l i) ∈ 𝒟 then J i else 0) := by
  rw [Finset.sum_apply]
  unfold poke
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← Finset.smul_sum]
  simp [note]

omit [Fintype Z] [DecidableEq Z] [DecidableEq ι] in
theorem poke_all (G : Links T ι) (J : ι → Mat (Fock Z))
    (F : (Fin n × T) → ℂ) : ∑ o, poke G J F o = play G J F := by
  ext1 j
  rw [poke_sum]
  simp [play]

end Layout


end Embed

end Exciton
