module

public import Exciton.FrozenSum

/-! Conditional neighbouring-sector comparison at fixed exchange temperature. Only the unconditional partition pays for defects. -/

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

variable {Q : Mat (Fock Z)}

def reserveCost (K d : ℕ) (γ b x : ℝ) :=
  2*(K:ℝ) + γ/2*(strength γ (3*b) d)^2*x

def stepFloor (p K : ℕ) (w u : ℝ) :=
  u / Real.exp (2*(2*((p:ℝ)*K))*(K+1)*(1+2*(w/u)))

theorem reserveCost_eq (K d : ℕ) (γ b β t : ℝ) :
    reserveCost K d γ b (β*t^2) = amount K β γ (strength γ (3*b) d) t := by
  unfold reserveCost amount toll
  ring

theorem stepFloor_pos (p K : ℕ) (w : ℝ) (hu : 0 < u) : 0 < stepFloor p K w u :=
  div_pos hu (Real.exp_pos _)

theorem stepFloor_le (p K : ℕ) (hw : 0 ≤ w) (hu : 0 < u) :
    stepFloor p K w u ≤ u :=
  div_le_self hu.le (Real.one_le_exp_iff.mpr (by positivity))

namespace Budget
variable {D}
variable (q : D.Budget G α g m p K d γ b β t)
include q

theorem held_step [Nonempty T] (hq : D.Held (D.thermal (bundle α g 0) β t) Q s)
    (hs : 2*(p*K)*s.card ≤ Fintype.card T) (hk : m = k+1 ∨ k = m+1)
    (hu : 0 < u) (hc : 2*(2*((p:ℝ)*K))*(reserveCost K d γ b (β*t^2)/u) ≤ β*(γ/2))
    (hz : u * D.packet α g 0 m β t ≤ massOf (partAt m Q) (D.thermal (bundle α g 0) β t)) :
    stepFloor p K (reserveCost K d γ b (β*t^2)) u * D.packet α g 0 m β t ≤
      massOf (partAt k Q) (D.thermal (bundle α g 0) β t) := by
  let A := D.thermal (bundle α g 0) β t
  let Z₀ := D.packet α g 0 m β t
  let C := strength γ (3*b) d
  let L := 2*((p:ℝ)*K)
  let W := amount K β γ C t
  have ha := D.thermal_adj (bundle_adj α g 0) β t
  have hb : 0 ≤ 3*b := by linarith [q.cap]
  have hw : Bound α g (3*b) := fun i => (q.bound i).trans (by linarith [q.cap])
  have h := (count_window q.gap.1 hb q.small q.cold).1
  obtain ⟨hl,hr⟩ := D.margin_in q.inside
  have hp : 0 ≤ Z₀ := zero_le_one.trans (D.packet_one q.route 0 hl hr β t)
  have hn : 0 ≤ W := amount_ge K q.temp.le q.gap.1 C t
  have hf := D.fault_density q.route 0 q.degree hb hw q.gap h q.temp.le q.size hl hr
  have he := (mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg (α:=ℝ) (Fintype.card T))).trans
    (D.held_reserve q.size ha hq (D.thermal_keep α g 0 β t m) q.inside hk hs)
  rw [reserveCost_eq] at hc ⊢
  have eq : ∀ a : ℝ, a*(W/u)*(u*Z₀) = a*W*Z₀ := by intro a; field_simp
  have ht := usable (mul_pos q.temp (half_pos q.gap.1)) (by positivity) he
    (show β*(γ/2)*D.bad m A ≤ (Fintype.card T:ℝ)*(W/u)*(u*Z₀) from
      by rw [eq]; exact hf) hc (by positivity)
  have hr' := D.held_transfers q.route q.degree hb hw q.gap h q.temp.le q.size hl hr hq
    (4*L*(K+1:ℝ)*(W/u)) k
  unfold stepFloor
  rw [div_mul_eq_mul_div,div_le_iff₀ (Real.exp_pos _),mul_comm _ (Real.exp _)]
  refine absorb (by positivity : 0 < (Fintype.card T:ℝ)) (by positivity) (by positivity) ht
    ?_ (by exact div_nonneg hn hu.le) (mass_ge (hq.part k) ha)
  rw [eq]
  exact hr'

end Budget
end Layout

end Embed

end Exciton
