module

public import Exciton.IslandCharge

/-! Each region closed under active spatial contacts conserves its own charge in that layer. -/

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

def encloses (G : Links T ι) (s q : Finset T) : Prop :=
  ∀ i, G.ends i ⊆ q → ∀ a ∈ G.ends i, a ∈ s → G.ends i ⊆ s

omit [Fintype ι] in
theorem region_change (hr : Routed D.label G g α) (hs : encloses G s q) (i : ι) :
    Commute (D.regionQ s) (change (feed G (mask q)) α g i) := by
  by_cases hm : G.ends i ⊆ q
  · apply Commute.smul_right
    by_cases hh : ∃ a ∈ G.ends i, a ∈ s
    · obtain ⟨a,ha,ha'⟩ := hh
      have he := hs i hm a ha ha'
      have hw : D.regionQ s = D.regionQ univ - D.regionQ (univ \ s) := by
        unfold regionQ
        rw [eq_sub_iff_add_eq,add_comm,sum_sdiff (subset_univ s)]
      rw [hw]
      exact (D.q_bundle α g i).sub_left (Commute.sum_left _ _ _ fun c hc =>
        D.q_remote hr (fun hi => (mem_sdiff.mp hc).2 (he hi)))
    exact Commute.sum_left _ _ _ fun c hc => D.q_remote hr (fun hi => hh ⟨c,hi,hc⟩)
  have hz : feed G (mask q) i = 0 := by
    simp [Links.ends,insert_subset_iff,singleton_subset_iff] at hm
    unfold feed
    by_cases hl : G.l i ∈ q
    · simp [mask,hm hl]
    simp [mask,hl]
  rw [change,hz,zero_smul]
  exact Commute.zero_right _

theorem region_layer (hr : Routed D.label G g α) (hs : encloses G s q)
    (τ t : ℝ) (f : ℝ → ℝ → ℝ) : Commute (D.regionQ s) (D.layer G α g τ t f (mask q)) := by
  have he : Commute (D.regionQ s) (D.taxed (change (feed G (mask q)) α g) t f) :=
    ((Commute.sum_left _ _ _ (fun a _ => D.q_energy a)).add_right
      ((Commute.sum_right _ _ _ (fun i _ => D.region_change hr hs i)).smul_right t)).sub_right
      (Commute.sum_left _ _ _ (fun a _ => D.q_source a f))
  apply Commute.smul_right
  refine (D.gates_comm _ _ (fun c _ => Commute.sum_left _ _ _ (fun a _ => D.q_proj a c))).mul_right ?_
  exact Commute.symm (show Through (D.regionQ s) _ _ from (he.smul_right (-τ)).symm.eq).exp

theorem inactive (hr : Routed D.label G g α) (ha : a ∉ q)
    (τ t : ℝ) (f : ℝ → ℝ → ℝ) :
    D.localQ a * D.layer G α g τ t f (mask q) = 0 ∧
    D.layer G α g τ t f (mask q) * D.localQ a = 0 := by
  have hs : encloses G {a} q := by
    intro i hi c hc he
    rw [mem_singleton.mp he] at hc
    exact (ha (hi hc)).elim
  have he := (D.region_layer hr hs τ t f).eq
  rw [regionQ,sum_singleton] at he
  rw [← he,and_self,layer,D.gates_apply,Matrix.mul_smul,← Matrix.mul_assoc,
    ← D.forced (mem_sdiff.mpr ⟨mem_univ a,ha⟩),← Matrix.mul_assoc,D.q_low,
    Matrix.zero_mul,Matrix.zero_mul,smul_zero]

end Layout

end Embed

end Exciton
