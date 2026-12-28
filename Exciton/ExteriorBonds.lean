module

public import Exciton.ExteriorUnits

/-! Retain the full spin generator and subtract just its contacts touching the marked region. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Embed.Layout

open Embed Cold Weak Virtual Magnet Circuit Thermal Ribbon Expansion
open scoped ComplexOrder ComplexConjugate MatrixOrder
variable {T ι Z R : Type} [Fintype T] [Fintype ι] [Fintype Z] [Fintype R]
    [DecidableEq T] [DecidableEq ι] [DecidableEq Z] {d : ℕ} {U γ b t β x ε C ρ : ℝ}
    {G : Links T ι} {g : Net Z R} {α : R → ι} {θ : R → ℝ} {δ ϕ : ι → ℝ}
    {V : ι → Mat (Fock Z)} {s r : Finset T} {F I J B : Finset ι}
    {M N : Mat (Fock Z)} {R₀ : ℝ}
variable (D : Layout T Z U)
open Defect Coupled Desk
open scoped Kronecker
variable {Y : Type} [Fintype Y] [DecidableEq Y]
    {e : Y ≃ D.Config} {H K : Mat D.Config} {A B : Mat (Fock Z)}
    {J L : Mat (Fock Z × Y)}

variable {a c : T}

theorem pair_external (e : Y ≃ D.Config) (hac : a ≠ c) (ha : a ∉ s) (hc : c ∉ s)
    (B : Mat (D.Spin a × D.Spin c)) :
    D.mixedPair e s a c B = outerCopy (Fock Z) (Desk.pull e (D.paired a c B)) := by
  simp only [mixedPair,mixedUnit,ite_eq_right ha,ite_eq_right hc,D.pair_steps hac B,
    map_sum,map_smul,map_mul,← mul_kronecker_mul,Matrix.mul_one]
  rfl

def mixedBond (e : Y ≃ D.Config) (s : Finset T) (G : Links T ι) (g : Net Z R)
    (α : R → ι) (δ ϕ : ι → ℝ) (i : ι) :=
  D.mixedPair e s (G.l i) (G.r i) (D.spinMatrix G g α i (δ i) (ϕ i))

def contactChange (e : Y ≃ D.Config) (s : Finset T) (G : Links T ι) (g : Net Z R)
    (α : R → ι) (δ ϕ : ι → ℝ) (F : Finset ι) (i : ι) :=
  (if i ∈ F then 0 else D.mixedBond e s G g α δ ϕ i) - D.mixedBond e ∅ G g α δ ϕ i

theorem baseline_space (e : Y ≃ D.Config) (G : Links T ι) (g : Net Z R)
    (α : R → ι) (δ ϕ : ι → ℝ) :
    ∑ i, D.mixedBond e ∅ G g α δ ϕ i =
      outerCopy (Fock Z) (Desk.pull e (D.network G g α δ ϕ)) := by
  rw [network,map_sum,map_sum]
  exact sum_congr rfl fun i _ => D.pair_external e (G.proper _) (notMem_empty _) (notMem_empty _) _

theorem change_zero (e : Y ≃ D.Config) (hs : footprint G F ⊆ s) {i : ι}
    (hi : i ∉ incident G s) (g : Net Z R) (α : R → ι) (δ ϕ : ι → ℝ) :
    D.contactChange e s G g α δ ϕ F i = 0 := by
  have hh (a) (ha : a ∈ G.ends i) : a ∉ s :=
    fun h => hi (in_incident.mpr ⟨a,h,ha⟩)
  have ha := hh (G.l i) (by simp [Links.ends])
  have hc := hh (G.r i) (by simp [Links.ends])
  have he : i ∉ F := fun h => ha (hs (mem_biUnion.mpr ⟨i,h,by simp [Links.ends]⟩))
  rw [contactChange,ite_eq_right he,mixedBond,mixedBond,
    D.pair_external e (G.proper _) ha hc,D.pair_external e (G.proper _)
      (notMem_empty _) (notMem_empty _),sub_self]

theorem change_sum (e : Y ≃ D.Config) (hs : footprint G F ⊆ s) (g : Net Z R)
    (α : R → ι) (δ ϕ : ι → ℝ) :
    ∑ i ∈ Fᶜ, D.mixedBond e s G g α δ ϕ i =
      outerCopy (Fock Z) (Desk.pull e (D.network G g α δ ϕ)) +
        ∑ i ∈ incident G s, D.contactChange e s G g α δ ϕ F i := by
  have hh := sum_subset (f:=D.contactChange e s G g α δ ϕ F) (subset_univ (incident G s))
    (fun i _ hi => D.change_zero e hs hi g α δ ϕ)
  rw [hh,← D.baseline_space,← sum_add_distrib]
  have he : Fᶜ = univ.filter (fun i => i ∉ F) := by ext; simp
  rw [he,sum_filter]
  refine sum_congr rfl fun i _ => ?_
  simp [contactChange]

theorem transfer_gain (e : Y ≃ D.Config) (hr : Routed D.label G g α)
    (hθ : D.Phases G g α θ δ ϕ) (hs : footprint G F ⊆ s) (u : ℝ) :
    D.Transfer e s (D.gain G (bundle α g θ) u Fᶜ)
      (outerCopy (Fock Z) (Desk.pull e ((-u) • D.network G g α δ ϕ)) +
        (-u) • ∑ i ∈ incident G s, D.contactChange e s G g α δ ϕ F i) := by
  rw [Desk.pull_real,← Complex.coe_smul (-u) (Desk.pull e _),map_smul,Complex.coe_smul,
    ← smul_add,← D.change_sum e hs]
  refine Transfer.real (Transfer.sum _ fun i _ => ?_) _
  rw [D.site_form hr (hθ.color i) (hθ.phase i)]
  exact D.transfer_pair e s _ _ _

end Embed.Layout

end Exciton
