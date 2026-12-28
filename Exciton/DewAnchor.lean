module

public import Exciton.DewSupport

/-! Locality of the simultaneous rotations and the omitted strong terms. -/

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

open Ribbon
variable {J F I B : Finset ι} {g' : Net Z R}

open Expansion
variable {ρ : ℝ} {Y : Finset ι}


variable {ε : ℝ} {c₀ : ℕ} {Ω : Finset ι}

variable (h : Parts D.total (D.pairH G) (D.pairP G) V G.near (2*d) γ b)
variable {z : ι → ℂ} {R₀ : ℝ}

def Anchored (G : Links T ι) (V : ι → Mat (Fock Z)) (F : Finset ι) :=
  (∀ i ∉ F, V i = 0) ∧
  (∀ a i, a ∈ G.ends i → D.P a * V i * D.P a = 0) ∧
  (∀ i, Based D.label (G.ends i) (V i))

omit [Fintype T] in
theorem from_routed (hr : Routed D.label G g α) (θ : R → ℝ) (F : Finset ι) :
    D.Anchored G (mute Fᶜ (bundle α g θ)) F := by
  refine ⟨fun i hi => ite_eq_left (mem_compl.mpr hi),?_,?_⟩
  · intro a i ha
    rw [mute]
    split
    · simp
    exact D.hop_free hr ha θ
  intro i
  rw [mute]
  split
  · exact Based.zero
  exact D.bundle_based (e:=id) hr (fun _ h => h) θ

omit [Fintype T] [Fintype ι] in
theorem Anchored.mute_more {D : Layout T Z U} (hv : D.Anchored G V F) (J : Finset ι) :
    D.Anchored G (mute J V) F := by
  refine ⟨fun i hi => by simp [mute,hv.1 i hi],?_,?_⟩
  · intro a i ha
    rw [mute]
    split
    · simp
    exact hv.2.1 a i ha
  intro i
  rw [mute]
  split
  · exact Based.zero
  exact hv.2.2 i

include h

theorem anchored_comm (hv : D.Anchored G V F) (hm : Based D.label s M)
    (hd : Disjoint (G.ends i) s) : Commute (h.generator i) M := by
  have ha : Based D.label (G.ends i) (D.pairH G i) :=
    (D.A_based (e:=id) (a:=G.l i) (by simp [Links.ends])).plus
      (D.A_based (e:=id) (a:=G.r i) (by simp [Links.ends]))
  exact (h.well i).pivot_commutes (ha.commute hm hd) ((hv.2.2 i).commute hm hd)

theorem thaw_comm (hv : D.Anchored G V F) (hj : J ⊆ F) (β t : ℝ) (z : ι → ℂ) :
    Commute (D.rotorSum h J t z) (D.thaw G β F) := by
  have ht : Based D.label (footprint G F)ᶜ (D.thaw G β F) :=
    (Based.sum _ fun a ha => D.A_based (e:=id) (a:=a) ha).real β
  refine Commute.sum_left _ _ _ fun i hi => ?_
  have hd : Disjoint (G.ends i) (footprint G F)ᶜ := by
    rw [disjoint_left]
    exact fun a ha he => (mem_compl.mp he) (mem_biUnion.mpr ⟨i,hj hi,ha⟩)
  exact ((D.anchored_comm h hv ht hd).smul_left _).smul_left _

end Layout

end Embed

end Exciton
