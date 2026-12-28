module

public import Exciton.ChargeMotion
public import Exciton.LayerCount
public import Exciton.RowGraph

/-! Transmit the partial charge of a reachable set through consecutive time layers. -/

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

variable {q : Finset T}

open Cascade
variable {ℰ 𝒜 𝒟 : Finset (Fin n × T)} {o : Fin n × T} {j₁ j₂ : Fin n}

omit [Fintype ι] [DecidableEq ι] in
theorem reach_encloses (hA : 𝒜 ⊆ ℰ) (G : Links T ι) (o : Fin n × T) (j : Fin n) :
    encloses G (atTime (reach (root o) (step G) ℰ) j) (atTime 𝒜 j) := by
  intro i hi a ha he c hc
  apply atTime_mem.mpr
  exact edge_mem (atTime_mem.mp he) (hA (atTime_mem.mp (hi hc)))
    (Or.inl ⟨rfl,i,ha,hc⟩)

theorem through_time (hr : Routed D.label G g α) (hA : 𝒜 ⊆ ℰ)
    (o : Fin n × T) (hj : j₁.val+1 = j₂.val) (τ t : ℝ) (f : ℝ → ℝ → ℝ) :
    let S := reach (root o) (step G) ℰ
    let M := fun j => D.layer G α g τ t f (mask (atTime 𝒜 j))
    D.regionQ (atTime S j₁) * M j₁ * M j₂ =
      M j₁ * (D.regionQ (atTime S j₂) * M j₂) := by
  intro S M
  rw [(D.region_layer hr (reach_encloses hA G o j₁) τ t f).eq,Matrix.mul_assoc]
  let F (a : T) := M j₁ * (D.localQ a * M j₂)
  have he (j : Fin n) : M j₁ * (D.regionQ (atTime S j) * M j₂) = ∑ a ∈ atTime S j, F a := by
    rw [regionQ,Matrix.sum_mul,Matrix.mul_sum]
  rw [he,he]
  have hz (a : T) (hn : a ∉ atTime 𝒜 j₁ ∨ a ∉ atTime 𝒜 j₂) : F a = 0 := by
    rcases hn with hn|hn
    · unfold F M
      rw [← Matrix.mul_assoc,(D.inactive hr hn τ t f).2,Matrix.zero_mul]
    unfold F M
    rw [(D.inactive hr hn τ t f).1,Matrix.mul_zero]
  have hw (j : Fin n) :
      ∑ a ∈ atTime S j, F a =
      ∑ a ∈ (atTime S j ∩ (atTime 𝒜 j₁ ∩ atTime 𝒜 j₂)), F a := by
    symm
    exact sum_subset inter_subset_left fun a h hn =>
      hz a (not_and_or.mp fun he => hn (mem_inter.mpr ⟨h,mem_inter.mpr he⟩))
  rw [hw,hw j₂]
  refine sum_congr ?_ fun _ _ => rfl
  ext a
  simp only [mem_inter,atTime_mem]
  exact ⟨fun ⟨h,hi,hk⟩ => ⟨edge_mem h (hA hk) (.inr ⟨rfl,.inl hj⟩),hi,hk⟩,
    fun ⟨h,hi,hk⟩ => ⟨edge_mem h (hA hi) (.inr ⟨rfl,.inr hj⟩),hi,hk⟩⟩

end Layout

end Embed

end Exciton
