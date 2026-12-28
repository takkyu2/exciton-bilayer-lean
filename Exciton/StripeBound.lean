module

public import Exciton.AcrossRibbon

/-! Projection-preserving trace estimate on arbitrary complex space-time patches. -/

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
variable {z' : Fin n → T → ℂ} {V' : Fin n → ι → Mat (Fock Z)}
    {q : Fin n → Finset T}

def SpanOK (p K d L n : ℕ) (γ b b' t τ : ℝ) :=
  0 < τ ∧ (∃ k, 0 < k ∧ n = k+k) ∧ |t| ≤ weakRadius p K γ b d ∧ winter p K γ ≤ n*τ ∧
  radius L ≤ Real.exp (τ*(γ/2)) ∧
  ∃ v C, τ*(γ/2) ≤ v ∧ Small γ (Real.exp (2*(v*2))*b') C t d ∧
    Layout.factor K (fare p K d (n*τ) γ b t + 1) (n*τ) γ C t ≤ Real.exp (n * Expansion.cost L)

theorem stripe_bound [Nonempty T] (hr : Routed D.label G g α) (hd : G.Degree d)
    (hb : 0 ≤ b) (hw : Bound α g b) (hg : D.uniform γ)
    (hK : ∀ a, Fintype.card (D.piece a).X ≤ K)
    (hm : D.margin m p) (hb' : 0 ≤ b') (ho : SpanOK p K d L n γ b b' t τ)
    (hv : ∀ j i, ‖V' j i‖ ≤ b')
    (hz : ∀ j a i, a ∈ G.ends i → D.P a * V' j i * D.P a = 0)
    (hq : ∀ j i a, a ∉ G.ends i → Commute (D.P a) (V' j i))
    (hx : ∀ j i, i ∉ incident G (q j) → V' j i = bundle α g 0 i)
    (hs : ∀ j i, Commute (V' j i) (numberBlock Z m))
    (hc : ∀ j a, ‖z' j a‖ ≤ radius L) (ha : ∀ j a, a ∉ q j → z' j a = 1) (hW : ‖W‖ ≤ 1) :
    ‖(W * sectionAt Z m m * Cascade.row (fun j => D.stripe (z' j) (V' j) τ t)).trace‖ ≤
      Real.exp (∑ j, (q j).card * Expansion.cost L) * (9 * D.packet α g 0 m (n*τ) t) := by
  obtain ⟨hτ,⟨k,hk,hn⟩,ht,hw',he,v,C,hv',hh,hl⟩ := ho
  have hn' : 0 < n := by omega
  have hβ : 0 < (n:ℝ)*τ := by positivity
  let ν := fare p K d (n*τ) γ b t + 1
  have hν : 0 ≤ ν := add_nonneg (fare_ge _ _ _ hβ.le hg.1 _ _) zero_le_one
  have hf : BoundedShift (taxBoth m ν 0) ν := by simpa using taxBoth_shift m hν 0
  have hZ := D.soft_cap hr hd hb hw hg hK hβ ht hw' hm
  have hZ' : 0 ≤ D.packet α g 0 m (n*τ) t :=
    mass_ge (section_cut ..) (D.thermal_adj (bundle_adj α g 0) _ _)
  apply D.wall_bound (c:=fun j => (q j).card * Expansion.cost L) hs (f:=taxBoth m ν 0)
    (by simp [taxBoth]) hn hk hW
  intro j
  refine (D.layer_shade hr hd hb' (hv j) (hz j) (hq j) hg hh hτ.le hv' hK hν hf (hx j) hk hn
    (fun a => (hc j a).trans he) (ha j)).trans ?_
  have hh' : 0 ≤ Layout.factor K ν (n*τ) γ C t := by unfold Layout.factor; positivity
  refine (mul_le_mul_of_nonneg_left hZ (pow_nonneg hh' _)).trans
    (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact (pow_le_pow_left₀ hh' hl (q j).card).trans_eq (by rw [← Real.exp_nat_mul]; congr 1; ring)

end Layout

end Embed

end Exciton
