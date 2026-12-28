module

public import Exciton.Stitch

/-! Exact contact variation at a time cut, for a general generator. -/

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

omit [Fintype ι] [DecidableEq ι] in
theorem Generator.curl {D : Layout T Z U} (h : D.Generator G V Λ)
    (z : T → ℂ) (s : Finset T) (i : ι) :
    bracket (∑ a ∈ s, z a • Λ a) (V i) =
      ((if G.l i ∈ s then z (G.l i) else 0) -
      (if G.r i ∈ s then z (G.r i) else 0)) • bracket (Λ (G.l i)) (V i) := by
  have he : bracket (Λ (G.r i)) (V i) = -bracket (Λ (G.l i)) (V i) := by
    apply eq_neg_of_add_eq_zero_right
    rw [Virtual.opposite,Virtual.opposite (Λ (G.r i)),← neg_add,← map_add,← Virtual.opposite]
    exact sub_eq_zero.mpr (h.ends i).eq
  let J := bracket (Λ (G.l i)) (V i)
  have hb (a : T) : -bracket (V i) (z a • Λ a) =
      (if G.l i = a then z a • J else 0) -
        (if G.r i = a then z a • J else 0) := by
    rw [map_smul,← smul_neg,← Virtual.opposite]
    by_cases hl : G.l i = a
    · subst a
      simp [J,(G.proper i).symm]
    by_cases hr : G.r i = a
    · subst a
      simp [hl,he,J]
    have hn : a ∉ G.ends i := by simp [Links.ends,Ne.symm hl,Ne.symm hr]
    have hh : bracket (Λ a) (V i) = 0 := sub_eq_zero.mpr (h.remote i a hn).eq
    simp [hl,hr,hh]
  rw [Virtual.opposite,map_sum,← sum_neg_distrib]
  simp only [hb,sum_sub_distrib,sum_ite_eq,sub_smul,ite_smul,zero_smul,J]

omit [Fintype ι] [DecidableEq ι] [Fintype T] in
theorem feed_live (ha : feed G (fun a => mask 𝒜 (j₀,a)) i ≠ 0) :
    (j₀,G.l i) ∈ 𝒜 ∧ (j₀,G.r i) ∈ 𝒜 := by
  by_contra! he
  by_cases hl : (j₀,G.l i) ∈ 𝒜
  · simp [feed,mask,he hl] at ha
  simp [feed,mask,hl] at ha

omit [Fintype ι] [DecidableEq ι] in
theorem slit_edge (hA : 𝒜 ⊆ ℰ) (o : Fin n × T)
    (ha : feed G (fun a => mask 𝒜 (j₀,a)) i ≠ 0) :
    let S := reach (root o) (loop G) ℰ
    (G.l i ∈ slit S j₀.succ ↔ (j₀,G.l i) ∈ S) ∧
    (G.r i ∈ slit S j₀.succ ↔ (j₀,G.l i) ∈ S) := by
  intro S
  obtain ⟨hl,hr⟩ := feed_live ha
  refine ⟨slit_active hA hl (.inr rfl),(slit_active hA hr (.inr rfl)).trans ?_⟩
  exact ⟨fun h => edge_mem h (hA hl) (.inl ⟨rfl,i,by simp [Links.ends],by simp [Links.ends]⟩),
    fun h => edge_mem h (hA hr) (.inl ⟨rfl,i,by simp [Links.ends],by simp [Links.ends]⟩)⟩

end Layout


end Embed

end Exciton
