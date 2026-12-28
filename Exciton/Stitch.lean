module

public import Exciton.Slit

/-! On a time cut every mismatch of the two local generators is annihilated by the gate. -/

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

def bridge (Λ : T → Mat (Fock Z)) (z : T → ℂ) (𝒟 : Finset (Fin n × T))
    (j : Fin (n+1)) := ∑ a ∈ slit 𝒟 j, z a • Λ a

def drape (F : (Fin n × T) → ℂ) (j : Fin n) := D.gates univ (fun a => F (j,a))

omit [Fintype ι] [DecidableEq ι] in
theorem Generator.stitch {D : Layout T Z U} (h : D.Generator G V Λ) (hA : 𝒜 ⊆ ℰ)
    (hM : ∀ a ∈ slit (reach (root o) (loop G) ℰ) 0, Commute (z a • Λ a) M) :
    Sewing M (D.drape (mask 𝒜)) D.total (bridge Λ z (reach (root o) (loop G) ℰ)) := by
  refine ⟨by simp only [bridge,slit_cyclic],Commute.sum_left _ _ _ hM,?_,
    fun j => Commute.sum_left _ _ _ fun a _ => (h.total a).smul_left _⟩
  intro j
  let K := reach (root o) (loop G) ℰ
  let q := atTime 𝒜 j
  let P := D.force (univ \ q)
  have hc (a : T) : Commute (z a • Λ a) P :=
    (D.force_comm (fun c _ => h.proj a c)).smul_left _
  have hz (a : T) (ha : (j,a) ∉ 𝒜) : (z a • Λ a) * P = 0 := by
    have he : D.P a * P = P := D.forced (mem_sdiff.mpr
      ⟨mem_univ _,fun hh => ha (atTime_mem.mp hh)⟩)
    rw [← he,Matrix.smul_mul,← Matrix.mul_assoc,h.low,Matrix.zero_mul,smul_zero]
  rw [drape,time_mask,D.gates_apply]
  change Through P _ _
  rw [Through]
  have hr (u : Fin (n+1)) (hu : u = j.castSucc ∨ u = j.succ) :
      bridge Λ z K u * P = ∑ a ∈ atTime K j, (z a • Λ a) * P := by
    rw [bridge,Matrix.sum_mul,slit,atTime,sum_filter,sum_filter]
    refine sum_congr rfl fun a _ => ?_
    by_cases ha : (j,a) ∈ 𝒜
    · have he := slit_active (G:=G) (o:=o) hA ha hu
      simp only [slit,mem_filter,mem_univ,true_and] at he
      simp only [K,he]
    simp [hz a ha]
  exact (hr _ (.inl rfl)).trans ((hr _ (.inr rfl)).symm.trans
    (Commute.sum_left _ _ _ fun a _ => hc a).eq)

end Layout


end Embed

end Exciton
