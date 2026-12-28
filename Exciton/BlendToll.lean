module

public import Exciton.BlendSources

/-! Paying simultaneously for the off-diagonal hopping and the exchange from the same local allowance. -/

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

variable {f : ℝ → ℝ → ℝ}

theorem reserve_cost (hg : 0 < γ) (hb : 0 ≤ b)
    (hc : Small γ (3*b) (strength γ (3*b) d) t d) (he : 0 ≤ β) :
    let C := strength γ (3*b) d
    Small γ b (C/2) t d ∧
      β*toll γ (C/2) t + loadAt (β*t^2) b γ d ≤ β*toll γ C t := by
  intro C
  have hx := hc.1
  have ht := hc.2.2
  refine ⟨⟨half_pos hx,?_,by unfold C; linarith⟩,?_⟩
  · unfold C
    linarith only [hc.2.1,mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) hb]
  have hd : (d:ℝ)*b^2 ≤ ((d:ℝ)*b)^2 := by
    rw [mul_pow]
    suffices hh : (d:ℝ) ≤ (d:ℝ)^2 from mul_le_mul_of_nonneg_right hh (sq_nonneg _)
    exact_mod_cast (show d ≤ d^2 by nlinarith)
  have hh : γ/2*(C/2)^2 + 2*(d*(b^2/γ)) ≤ γ/2*C^2 := by
    unfold C strength
    field_simp
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) hb,sq_nonneg ((d:ℝ)*b)]
  rw [toll,toll,loadAt,abs_of_nonneg (mul_nonneg he (sq_nonneg t))]
  linarith only [mul_le_mul_of_nonneg_right hh (mul_nonneg he (sq_nonneg t))]

omit [Fintype T] in
theorem all_gain (G : Links T ι) (V : ι → Mat (Fock Z)) (J : Finset ι) (x : ℝ) :
    D.gain G V x J = D.gain G (mute (univ \ J) V) x univ := by
  rw [gain,gain]
  apply congrArg (fun A : Mat (Fock Z) => (-x) • A)
  rw [← sum_subset (subset_univ J) (f:=D.second G (mute (univ \ J) V))]
  · exact sum_congr rfl fun i hi => by simp [second,mute,hi]
  intro i _ hi
  simp [second,mute,hi]

theorem sparse_bracket (hr : Routed D.label G g α)
    (hg : D.uniform γ) (hd : G.Degree d) (hw : Bound α g b)
    (θ : R → ℝ) (x : ℝ) (J : Finset ι) (a : T) (i j : D.Spin a) :
    let L := D.unit a i j
    let A := D.gain G (bundle α g θ) x J
    Guard (Lᴴ * (A*L-L*A)) (loadAt x b γ d • (1:Mat (Fock Z))) := by
  intro L A
  have hn : ‖L‖ ≤ 1 := D.one_norm a i j
  have hn' : ‖Lᴴ‖ ≤ 1 := by rwa [← star_eq_conjTranspose,norm_star]
  apply Guard.norm
  refine (norm_mul_le ..).trans ((mul_le_of_le_one_left (norm_nonneg _) hn').trans ?_)
  unfold A
  rw [all_gain,mute_eq]
  exact D.comm_gain (dial_route hr _) hg hd (cut_bound hw _) θ x a _ hn

end Layout

end Embed

end Exciton
