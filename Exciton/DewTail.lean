module

public import Exciton.DewDifference
public import Exciton.ForceSet

/-! A strong island contributes either its multiplet projector or an exponentially small Gibbs remainder. -/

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

open Expansion
variable {ρ : ℝ} {Y : Finset ι}


variable {ε : ℝ} {c₀ : ℕ} {Ω : Finset ι}

variable (h : Parts D.total (D.pairH G) (D.pairP G) V G.near (2*d) γ b)
variable {z : ι → ℂ} {R₀ : ℝ}

def remainderAt (β : ℝ) (a : T) := exp ((-β) • D.A a) - D.P a

omit [Fintype T] [DecidableEq T] in
theorem exact_low (a : T) (β : ℝ) : exp ((-β) • D.A a) * D.P a = D.P a := by
  have hh : Through (D.P a) ((-β) • D.A a) 0 := by
    rw [Through,Matrix.smul_mul,(D.base a).well.low,smul_zero,Matrix.mul_zero]
  rw [hh.exp,NormedSpace.exp_zero,Matrix.mul_one]

omit [Fintype T] [DecidableEq T] in
theorem tail_bound (hg : D.uniform γ) (hβ : 0 ≤ β) (a : T) :
    ‖D.remainderAt β a‖ ≤ Real.exp (-(β*γ)) := by
  let L := D.A a + γ • D.P a
  have h := (D.piece a).lower hg.1 (hg.2 a)
  have hl : γ • (1:Mat (Fock Z)) ≤ L := by
    have he : γ • (1-D.P a) ≤ D.A a := h.gap
    rw [smul_sub,sub_le_iff_le_add] at he
    exact he
  have ha : L.IsHermitian := h.adj.add (h.cut.adj.smul (by simp [IsSelfAdjoint]))
  have hc : Growth ((-β) • L) (-(β*γ)) := by
    rw [Growth,symm_real,symm_self ha,← neg_mul,← smul_smul,neg_smul,neg_smul]
    exact neg_le_neg (smul_le_smul_of_nonneg_left hl hβ)
  have hs : Through (1-D.P a) ((-β) • L) ((-β) • D.A a) := by
    apply Through.real
    rw [Through,show L = D.A a + γ • D.P a from rfl,Matrix.add_mul,Matrix.mul_sub,
      Matrix.mul_one,(D.base a).well.low,Matrix.smul_mul,Matrix.mul_sub,
      Matrix.mul_one,(D.base a).well.cut.square,sub_self,smul_zero,add_zero,
      Matrix.sub_mul,Matrix.one_mul,(D.base a).well.start]
  have he : exp ((-β) • L) * (1-D.P a) = D.remainderAt β a := by
    have ht : Commute (D.P a) (D.A a) := (D.base a).well.projection_commutes (Commute.refl _)
    rw [hs.exp,Matrix.sub_mul,Matrix.one_mul,(ht.smul_right (-β)).exp_right.eq,D.exact_low]
    rfl
  rw [← he]
  exact (norm_mul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _)
    (D.base a).well.cut.flip.norm_le).trans hc.exp_le)

omit [Fintype T] [DecidableEq T] in
theorem remainder_based (a : T) (β : ℝ) : Based D.label {a} (D.remainderAt β a) :=
  ((D.A_based (a:=a) (e:=id) (mem_singleton_self a)).real _).heat.sub
    (D.P_based (e:=id) (mem_singleton_self a))

end Layout

end Embed

end Exciton
