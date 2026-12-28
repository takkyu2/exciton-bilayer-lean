module

public import Exciton.SpinActs
public import Exciton.SpinPopulation

/-! Exact exponentials and matrix elements in the low band with the original physical trace. -/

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

def columns (v : D.Config) (x : Fock Z) : Matrix (Fock Z) D.Config ℂ :=
  Matrix.of fun i u => D.spinUnit u v i x

theorem movesAs_iff : D.MovesAs M H ↔ ∀ v x, Through (D.columns v x) M H := by
  have he (u v : D.Config) (y x : Fock Z) :
      (∑ w, H w u • D.spinUnit w v) y x = (D.columns v x * H) y u := by
    rw [Matrix.sum_apply,Matrix.mul_apply]
    exact sum_congr rfl fun w _ => by rw [Matrix.smul_apply,smul_eq_mul,mul_comm]; rfl
  constructor
  · intro h v x
    unfold Through
    ext y u
    rw [← he,← h u v]
    rfl
  intro h u v
  ext y x
  rw [he,← h v x]
  rfl

variable {D}

theorem MovesAs.heat (h : D.MovesAs M H) (β : ℝ) :
    D.MovesAs (exp ((-β) • M)) (exp ((-β) • H)) :=
  D.movesAs_iff.mpr fun v x => ((D.movesAs_iff.mp h v x).real _).exp

theorem MovesAs.trace (h : D.MovesAs M H) (u v : D.Config) :
    (M * D.spinUnit u v).trace = H v u := by
  rw [h u v,trace_sum,sum_eq_single v]
  · rw [trace_smul,smul_eq_mul,spinUnit,D.units_trace,mul_one]
  · intro w _ he
    rw [trace_smul,smul_eq_mul,D.spin_off w v he,mul_zero]
  simp

theorem MovesAs.self (h : D.MovesAs M H) (hm : M.IsHermitian) :
    H.IsHermitian := by
  ext u v
  rw [conjTranspose_apply,← h.trace u v,← h.trace v u,← Matrix.trace_conjTranspose,
    conjTranspose_mul,hm.eq,spinUnit,D.units_star,Matrix.trace_mul_comm]

end Layout


end Embed

end Exciton
