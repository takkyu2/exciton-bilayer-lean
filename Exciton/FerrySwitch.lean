module

public import Exciton.FerryLink
public import Exciton.CarryAdj

/-! Orientation-independent single steps inside a prescribed finite set. -/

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

open Kraus
variable (f e : D.Config) {J : Finset ι}

omit [Fintype ι] in
theorem lane_flip (h : D.lane f e G g α w a c) : D.lane f e G g α w c a := by
  obtain ⟨i,hi,h⟩ := h
  refine ⟨i,by ext; simp [hi,or_comm],?_⟩
  have hh := h.adjoint
  rw [conjTranspose_smul,star_trivial,sendTo,conjTranspose_mul,D.unit_star,D.unit_star,
    conjTranspose_neg,(D.second_self G (bundle_adj α g 0) i).eq] at hh
  exact hh

omit [Fintype ι] in
theorem local_lane (hr : Routed D.label G g α) (hu : D.matched G g α i u)
    (hw : 0 ≤ w) (hle : w ≤ (D.fareAt f e G g α i u).re)
    (hi : G.ends i = {a,c}) : D.lane f e G g α w a c := by
  have hh : D.lane f e G g α w (G.l i) (G.r i) := ⟨i,rfl,D.send_part f e hr hu hw hle⟩
  have hp := G.proper i
  have hl : G.l i = a ∨ G.l i = c := by
    simpa using (show G.l i ∈ ({a,c}:Finset T) by rw [← hi]; simp [Links.ends])
  have hx : G.r i = a ∨ G.r i = c := by
    simpa using (show G.r i ∈ ({a,c}:Finset T) by rw [← hi]; simp [Links.ends])
  rcases hl with rfl|rfl <;> rcases hx with h|h
  · exact (hp h.symm).elim
  · subst c; exact hh
  · subst a; exact D.lane_flip f e hh
  exact (hp h.symm).elim

def within (G : Links T ι) (s : Finset T) := univ.filter fun i => G.ends i ⊆ s

omit [Fintype T] [DecidableEq ι] in
theorem within_inside (G : Links T ι) (s : Finset T) : footprint G (within G s) ⊆ s := by
  intro a ha
  obtain ⟨i,hi,he⟩ := mem_biUnion.mp ha
  exact (mem_filter.mp hi).2 he

omit [Fintype T] [DecidableEq ι] in
theorem within_incident (G : Links T ι) (s : Finset T) : within G s ⊆ incident G s := by
  intro i hi
  have hl : G.l i ∈ G.ends i := by simp [Links.ends]
  exact in_incident.mpr ⟨_,(mem_filter.mp hi).2 hl,hl⟩

omit [Fintype T] in
theorem lane_part (hr : Routed D.label G g α)
    (hc : D.concord G g α (incident G s))
    (hl : D.lane f e G g α w a c) (ha : a ∈ s) (hc' : c ∈ s) (hx : 0 ≤ x) :
    Part ((x*w) • D.sendTo f e a c)
      (D.gain G (bundle α g 0) x (within G s)) := by
  obtain ⟨i,hi,h⟩ := hl
  have hm : i ∈ within G s := mem_filter.mpr ⟨mem_univ _,by rw [hi]; exact insert_subset ha (singleton_subset_iff.mpr hc')⟩
  rw [gain,neg_smul x,← smul_neg x,← Finset.sum_neg_distrib,mul_smul]
  refine Part.scale (h.trans (chosen (f:=fun i => -D.second G (bundle α g 0) i) ?_ hm)) hx
  intro j hj
  obtain ⟨v,hv⟩ := hc j (within_incident G s hj)
  exact D.carry_second hr hv

end Layout

end Embed

end Exciton
