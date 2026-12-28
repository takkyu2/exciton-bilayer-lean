module

public import Exciton.GateDiscount
public import Exciton.PushPulse
public import Exciton.Activity

/-! Adding one complex variable per island costs only the activated volume. -/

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

def feed (G : Links T ι) (z : T → ℂ) (i : ι) := z (G.l i) * z (G.r i)

def layer (G : Links T ι) (α : R → ι) (g : Net Z R) (τ t : ℝ) (f : ℝ → ℝ → ℝ)
    (z : T → ℂ) :=
  Real.exp (τ * D.floorAt α g t f) •
    (D.gates univ z * exp ((-τ) • D.taxed (change (feed G z) α g) t f))

theorem layer_le (hr : Routed D.label G g α) (hd : G.Degree d) (hb : 0 ≤ b) (hw : Bound α g b)
    (hg : D.uniform γ) (he : 0 ≤ τ)
    (h : Small γ (inflation b (r₀^2) (τ*(γ/2))) C t d)
    (hK : ∀ a, Fintype.card (D.piece a).X ≤ K)
    (hν : 0 ≤ ν) (hf : BoundedShift f ν)
    (hr₀ : 1 ≤ r₀) (hw₀ : r₀ ≤ Real.exp (τ*(γ/2)))
    (hz : ∀ a, ‖z a‖ ≤ r₀) (hz' : ∀ a ∉ s, z a = 1) :
    ‖D.layer G α g τ t f z‖ ≤ Real.exp (τ*(s.card * excess K ν γ C t)) := by
  have hl (i : ι) : ‖feed G z i‖ ≤ r₀^2 := by
    rw [feed,norm_mul,pow_two]
    exact mul_le_mul (hz _) (hz _) (norm_nonneg _) (zero_le_one.trans hr₀)
  have hx (i : ι) (hi : i ∉ incident G s) : feed G z i = 1 := by
    have hm (a : T) (ha : a ∈ G.ends i) := hz' a (fun h' => hi (in_incident.mpr ⟨a,h',ha⟩))
    simp [feed,hm (G.l i) (by simp [Links.ends]),hm (G.r i) (by simp [Links.ends])]
  let v := τ*(γ/2)
  have hp := D.pulse_bound hr hd hb hw hg he h hK hν hf (sq_nonneg _) hl hx
  have hq := D.gates_paid univ s z v (fun a _ => (hz a).trans hw₀)
    (fun a ha => by rw [hz' a ha,norm_one])
  rw [univ_inter] at hq
  rw [layer,norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]
  refine (mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) ((norm_mul_le _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) hq).trans hp))) (Real.exp_pos _).le).trans_eq ?_
  · rw [Matrix.mul_assoc,← Matrix.mul_assoc (exp _),neg_smul v (D.faultsAt s),← Matrix.exp_add_of_commute _ _
      (Commute.refl _).neg_left,neg_add_cancel,exp_zero,Matrix.one_mul]
  rw [← Real.exp_add]
  congr 1
  ring

end Layout

end Embed

end Exciton
