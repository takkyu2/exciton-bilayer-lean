module

public import Exciton.ChargeSlice
public import Exciton.Signals

/-! The microscopic Fock heat stack satisfies both cancellation conditions for charge propagation. -/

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

theorem tame_layer (hr : Routed D.label G g α) (hd : G.Degree d) (hb : 0 ≤ b) (hw : Bound α g b)
    (hg : D.uniform γ) (he : 0 ≤ τ)
    (h : Small γ (inflation b ((radius (Cascade.span d))^2) (τ*(γ/2))) C t d)
    (hK : ∀ a, Fintype.card (D.piece a).X ≤ K)
    (hν : 0 ≤ ν) (hf : BoundedShift f ν)
    (hw₀ : radius (Cascade.span d) ≤ Real.exp (τ*(γ/2)))
    (hc : τ * excess K ν γ C t ≤ Expansion.cost (Cascade.span d)) :
    Tame (D.layer G α g τ t f) (Cascade.span d) := by
  refine ⟨fun _ h => D.layer_diff G α g τ t f h, ?_⟩
  intro s z hz hz'
  refine (D.layer_le hr hd hb hw hg he h hK hν hf (radius_gt _).le hw₀ hz hz').trans
    (Real.exp_le_exp.mpr ?_)
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hc (by positivity)

theorem signal_off (hr : Routed D.label G g α) (o : Fin (n+1) × T)
    (S : Finset (Fin (n+1) × T)) (ho : o ∉ S) (τ t : ℝ) (f : ℝ → ℝ → ℝ) :
    signal D.localQ o * stream (D.layer G α g τ t f) (mask S) = 0 := by
  rw [Cascade.signal,stream_mask,Cascade.row,← Matrix.mul_assoc]
  split
  next he =>
    have h₀ : o.2 ∉ atTime S 0 := fun h => ho (by simpa [← he] using atTime_mem.mp h)
    rw [(D.inactive hr h₀ τ t f).1,Matrix.zero_mul]
  rw [Matrix.zero_mul,Matrix.zero_mul]

theorem signal_zero (hr : Routed D.label G g α)
    (S : Finset (Fin (n+1) × T)) (o : Fin (n+1) × T)
    (hn : (reach (root o) (step G) S).card < n+1)
    (A : Finset (Fin (n+1) × T)) (hA : A ⊆ S) (τ t : ℝ) (f : ℝ → ℝ → ℝ) :
    D.regionQ (atTime (reach (root o) (step G) S) 0) *
      stream (D.layer G α g τ t f) (mask A) = 0 := by
  obtain ⟨k,hk⟩ := empty_layer hn
  rw [stream_mask]
  exact blocked (Q:=fun i => D.regionQ (atTime (reach (root o) (step G) S) i))
    (fun _ _ hj => D.through_time hr hA o hj τ t f) k (by simp [hk,regionQ])

end Layout

end Embed

end Exciton
