module

public import Exciton.RaisedTrace

/-! One reflected moment at the full inverse temperature, independent of the other layers. -/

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

def ribbon (z : T → ℂ) (V : ι → Mat (Fock Z)) (τ t : ℝ) (n : ℕ) (f : ℝ → ℝ → ℝ) :=
  D.gates univ z * exp (D.thermal V τ t + (n:ℝ)⁻¹ • Thermal.source Z f)

theorem layer_shade (hr : Routed D.label G g α) (hd : G.Degree d)
    (hb : 0 ≤ b') (hv : ∀ i, ‖V i‖ ≤ b')
    (hz : ∀ a i, a ∈ G.ends i → D.P a * V i * D.P a = 0)
    (hq : ∀ i a, a ∉ G.ends i → Commute (D.P a) (V i))
    (hg : D.uniform γ) (h : Small γ (Real.exp (2*(v*2))*b') C t d)
    (he : 0 ≤ τ) (ht : τ*(γ/2) ≤ v) (hK : ∀ a, Fintype.card (D.piece a).X ≤ K)
    (hν : 0 ≤ ν) (hf : BoundedShift f ν)
    (hx : ∀ i ∉ incident G s, V i = bundle α g 0 i)
    (hk : 0 < k) (hn : n = k+k)
    (hc : ∀ a, ‖z a‖ ≤ Real.exp (τ*(γ/2))) (ha : ∀ a ∉ s, z a = 1) :
    Ribbon.shade k (D.ribbon z V τ t n f) ≤
    (Layout.factor K ν (n*τ) γ C t)^s.card *
      (exp (D.thermal (bundle α g 0) (n*τ) t + Thermal.source Z f)).trace.re := by
  subst n
  let v' := τ*(γ/2)
  have hh := D.gates_paid univ s z v' (fun a _ => hc a)
    (fun a hh => by rw [ha _ hh,norm_one])
  rw [univ_inter] at hh
  have hx₀ := shade_left k hh (exp (v' • D.faultsAt s) *
    exp (D.thermal V τ t + ((k+k:ℕ):ℝ)⁻¹ • Thermal.source Z f))
  rw [Matrix.mul_assoc,← Matrix.mul_assoc (exp _),neg_smul v' (D.faultsAt s),
    ← Matrix.exp_add_of_commute _ _ (Commute.refl _).neg_left,
    neg_add_cancel,exp_zero,Matrix.one_mul] at hx₀
  exact hx₀.trans (push_shade hk fun _ hu => D.raised_trace hr hd hb hv hz hq hg h he ht hK
    hν hf hx (by omega) hu)

end Layout

end Embed

end Exciton
