module

public import Exciton.SingletIsland

/-! A transported local symmetry, with both the diagonal charge and the spin raising generator as instances. -/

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

structure Generator (G : Links T ι) (V : ι → Mat (Fock Z)) (Λ : T → Mat (Fock Z)) : Prop where
  low : ∀ a, Λ a * D.P a = 0
  proj : ∀ a c, Commute (Λ a) (D.P c)
  total : ∀ a, Commute (Λ a) D.total
  remote : ∀ i a, a ∉ G.ends i → Commute (Λ a) (V i)
  whole : ∀ i, Commute (∑ a, Λ a) (V i)

omit [Fintype ι] in
theorem charge_generator (hr : Routed D.label G g α) :
    D.Generator G (bundle α g 0) D.localQ :=
  ⟨D.q_low,D.q_proj,D.q_energy,fun _ _ => D.q_remote hr, D.q_bundle α g⟩

omit [Fintype ι] in
theorem spin_generator (hr : Routed D.label G g α) :
    D.Generator G (bundle α g 0) D.raiser := by
  refine ⟨D.raiser_low,D.raiser_proj,fun a => Commute.sum_right _ _ _ (fun c _ =>
    D.raiser_energy a c),?_,?_⟩
  · intro i a ha
    have hh {x y : Z} (hx : D.label x ∈ G.ends i) (hy : D.label y ∈ G.ends i) :
        Commute (D.raiser a) (bondOp x y) := by
      have hn : D.label x ≠ a := fun e => ha (e ▸ hx)
      have hm : D.label y ≠ a := fun e => ha (e ▸ hy)
      exact sub_eq_zero.mp (show bracket (D.raiser a) (bondOp x y) = 0 by
        simp [D.raiser_hop,hn,hm])
    exact comm_bundle (fun _ he => hh (hr.at_ends he).1 (hr.at_ends he).2)
      (fun _ he => hh (hr.at_ends he).2 (hr.at_ends he).1) _
  intro i
  have hh (x y : Z) : Commute (∑ a, D.raiser a) (bondOp x y) := by
    have he : bracket (∑ a, D.raiser a) (bondOp x y) = 0 := by
      rw [Circuit.bracket_sum]
      simp [D.raiser_hop,sum_sub_distrib]
    exact sub_eq_zero.mp he
  exact comm_bundle (fun _ _ => hh ..) (fun _ _ => hh ..) _

omit [Fintype ι] [DecidableEq ι] in
theorem Generator.ends {D : Layout T Z U} (h : D.Generator G V Λ) (i : ι) :
    Commute (Λ (G.l i) + Λ (G.r i)) (V i) := by
  have hh : ∑ a ∈ G.ends i, Λ a = (∑ a, Λ a) - ∑ a ∈ univ \ G.ends i, Λ a := by
    rw [eq_sub_iff_add_eq,add_comm,sum_sdiff (subset_univ _)]
  rw [Links.ends,sum_pair (G.proper i)] at hh
  rw [hh]
  exact (h.whole i).sub_left (Commute.sum_left _ _ _ fun a ha =>
    h.remote i a (mem_sdiff.mp ha).2)

end Layout

end Embed

end Exciton
