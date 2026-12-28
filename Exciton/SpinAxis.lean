module

public import Exciton.TurnEigen

/-! The physical common twist is opposite on the two CAR species after the hole transformation. -/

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

def jumpAt (a b c : T) : ℝ := (if a = b then 1 else 0) - (if a = c then 1 else 0)

def RouteAngle (G : Links T ι) (α : R → ι) (g : Net Z R) (θ : R → ℝ) (δ : ι → ℝ) :=
  ∀ r, θ r = δ (α r) * jumpAt (G.l (α r)) (D.label (g.dst r)) (D.label (g.src r))

def spinAxis (a : T) (u : ℝ) := ((u:ℂ) * Complex.I) • D.localQ a

def blockAxis (G : Links T ι) (δ : ι → ℝ) (i : ι) := D.spinAxis (G.l i) (δ i)

def rotate (G : Links T ι) (V : ι → Mat (Fock Z)) (δ : ι → ℝ) (s : ℝ) :=
  ∑ i, actBy (s • D.blockAxis G δ i) (V i)

omit [Fintype T] in
theorem charge_psi (a : T) (x y : Z) (b : Bool) :
    bracket (D.localQ a) (psi (x,b) (y,b)) =
      ((jumpAt a (D.label x) (D.label y):ℝ):ℂ) •
        ((if b then (-1:ℂ) else 1) • psi (x,b) (y,b)) := by
  rw [D.q_sum,localSum,Virtual.opposite,map_sum,← sum_neg_distrib]
  simp only [← Virtual.opposite _ (psi (x,b) (y,b)),charge_bracket,← Finset.sum_smul,
    sum_sub_distrib,sum_ite_eq',mem_filter,mem_univ,true_and,jumpAt]
  simp [eq_comm,apply_ite Complex.ofReal]

omit [Fintype T] in
theorem axis_psi (a : T) (x y : Z) (b : Bool) (s u : ℝ) :
    actBy (s • D.spinAxis a u) (psi (x,b) (y,b)) =
      Complex.exp (((s * (u * jumpAt a (D.label x) (D.label y)):ℝ):ℂ) * Complex.I *
        (if b then (-1:ℂ) else 1)) • psi (x,b) (y,b) := by
  have h := D.charge_psi a x y b
  rw [smul_smul] at h
  rw [spinAxis,← Complex.coe_smul,smul_smul,act_eigen h]
  simp only [Complex.ofReal_mul]
  congr 2
  ring

def axial (x y : Z) (t u : ℝ) :=
  weight t u • psi (x,false) (y,false) + weight t (-u) • psi (x,true) (y,true)

omit [Fintype T] in
theorem axis_bond (a : T) (x y : Z) (s u t : ℝ) :
    actBy (s • D.spinAxis a u) (weight t 0 • bondOp x y) =
      axial x y t (s * (u * jumpAt a (D.label x) (D.label y))) := by
  rw [act_scale,psi_bond,act_add,D.axis_psi,D.axis_psi,smul_add,smul_smul,smul_smul]
  simp [axial,weight]

theorem axial_adj (x y : Z) (t u : ℝ) : (axial x y t u)ᴴ = axial y x t (-u) := by
  simp only [axial,conjTranspose_add,conjTranspose_smul,psi_adj,Complex.star_def,weight_conj]

omit [Fintype T] in
theorem axis_edge (a : T) (x y : Z) (s u t : ℝ) :
    actBy (s • D.spinAxis a u) (singleLink x y (weight t 0)) =
      -(axial x y t (s*(u*jumpAt a (D.label x) (D.label y))) +
        (axial x y t (s*(u*jumpAt a (D.label x) (D.label y))))ᴴ) := by
  have he : (weight t 0 • bondOp x y)ᴴ = weight t 0 • bondOp y x := by
    simp [psi_bond,psi_adj]
  have hp : jumpAt a (D.label y) (D.label x) = - jumpAt a (D.label x) (D.label y) :=
    (neg_sub ..).symm
  rw [singleLink,he,show ∀ A B : Mat (Fock Z), actBy A (-B) = -actBy A B by
    intros; simp [actBy],act_add,D.axis_bond,D.axis_bond,hp,mul_neg,mul_neg,axial_adj]

end Layout


end Embed

end Exciton
