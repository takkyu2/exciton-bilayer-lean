module

public import Exciton.TotalCurve

/-! A vertex coboundary removing the twist on the test contact. -/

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
variable {ℰ 𝒜 𝒟 : Finset (Fin n × T)} {o : Fin n × T} {j₀ : Fin n}
variable {F : (Fin n × T) → ℂ}
variable {J : ι → Mat (Fock Z)} {ζ : ℂ}
open scoped Kronecker
variable {x₁ x₂ : Z} {u₀ : ℝ}

def prune (G : Links T ι) (δ : ι → ℝ) (i j : ι) :=
  δ j - δ i * jumpAt (G.l i) (G.l j) (G.r j)

omit [Fintype T] [Fintype ι] [DecidableEq ι] in
theorem prune_bound (hd : ∀ i, |δ i| ≤ 1) (G : Links T ι) (i j : ι) :
    |prune G δ i j| ≤ 2 := by
  have he : |jumpAt (G.l i) (G.l j) (G.r j)| ≤ 1 := by
    unfold jumpAt
    split_ifs <;> norm_num
  rw [prune]
  refine (abs_sub ..).trans ?_
  rw [abs_mul]
  linarith [hd j,mul_le_mul (hd i) he (abs_nonneg _) zero_le_one]

omit [Fintype ι] [DecidableEq ι] in
theorem axis_curl (h : D.Generator G V D.localQ) (δ : ι → ℝ) (i j : ι) :
    Complex.I • jab G V D.localQ δ j + bracket (-D.blockAxis G δ i) (V j) =
      Complex.I • jab G V D.localQ (prune G δ i) j := by
  have he : bracket (D.localQ (G.l i)) (V j) =
      ((jumpAt (G.l i) (G.l j) (G.r j):ℝ):ℂ) • bracket (D.localQ (G.l j)) (V j) := by
    simpa [jumpAt,eq_comm,apply_ite Complex.ofReal] using
      h.curl 1 {G.l i} j
  rw [blockAxis,spinAxis,Virtual.opposite (-_),map_neg,neg_neg,map_smul,
    Virtual.opposite (V j),he,jab,jab,prune,Complex.ofReal_sub,Complex.ofReal_mul]
  module

omit [DecidableEq ι] in
theorem prune_change (h : D.Generator G V D.localQ) (δ : ι → ℝ) (i : ι) :
    HasDerivAt (fun s : ℝ => actBy (s • (-D.blockAxis G δ i)) (D.rotate G V δ s))
      (Complex.I • ∑ j, jab G V D.localQ (prune G δ i) j) 0 := by
  have hh := action_deriv (D.rotate_change G V δ 0) (-D.blockAxis G δ i)
  have he : ∀ B : Mat (Fock Z), actBy 0 B = B := by intros; simp [actBy]
  rw [D.rotate_zero,D.rotate_zero,zero_smul,he,Finset.smul_sum,map_sum,
    ← sum_add_distrib] at hh
  rw [Finset.smul_sum]
  simp_rw [D.axis_curl h] at hh
  exact hh

omit [DecidableEq ι] in
theorem prune_current (G : Links T ι) (V : ι → Mat (Fock Z)) (δ : ι → ℝ)
    (β t : ℝ) (m : ℕ) (i : ι) (s : ℝ) :
    D.pointBook (sectionAt Z m m) β t G V δ i s =
      D.viewAt (jab G V D.localQ δ i * sectionAt Z m m) β t
        (actBy (s • (-D.blockAxis G δ i)) (D.rotate G V δ s)) := by
  have ha : Commute (-(s • D.blockAxis G δ i)) D.total :=
    (((D.q_energy _).smul_left _).smul_left _).neg_left
  have hc : Commute (-(s • D.blockAxis G δ i)) (sectionAt Z m m) :=
    (((D.q_section ..).smul_left _).smul_left _).neg_left
  rw [pointBook,fluxBook,viewAt,← act_trace (-(s • D.blockAxis G δ i)),actBy_prod,
    actBy_prod,act_back,act_trivial hc,act_exp,act_real,act_add,act_trivial ha,
    act_real,viewAt,smul_neg]

end Layout


end Embed

end Exciton
