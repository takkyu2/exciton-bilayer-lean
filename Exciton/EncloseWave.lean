module

public import Exciton.EncloseArea
public import Exciton.PhaseMesh

/-! An exact quadrature for both conserved numbers with independently bounded factors. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Embed.Layout

open Embed Cold Weak Virtual Magnet Circuit Thermal Ribbon Expansion
open scoped ComplexOrder ComplexConjugate MatrixOrder
variable {T ι Z R : Type} [Fintype T] [Fintype ι] [Fintype Z] [Fintype R]
    [DecidableEq T] [DecidableEq ι] [DecidableEq Z] {d : ℕ} {U γ b t β x ε C ρ : ℝ}
    {G : Links T ι} {g : Net Z R} {α : R → ι} {θ : R → ℝ} {δ ϕ : ι → ℝ}
    {V : ι → Mat (Fock Z)} {s r : Finset T} {F I J B : Finset ι}
    {M N : Mat (Fock Z)} {R₀ : ℝ}
variable (D : Layout T Z U)

open Defect Coupled
variable {m k n : ℕ}

def wave (a : Fin n) (x : ℝ) := Complex.exp (x * mesh n a * Complex.I)

theorem wave_add (a : Fin n) (x y : ℝ) : wave a (x+y) = wave a x * wave a y := by
  simp only [wave,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem wave_norm (a : Fin n) (x : ℝ) : ‖wave a x‖ = 1 := by
  simp [wave,Complex.norm_exp,real_mesh]

theorem wave_sum (hm : m < n) (hk : k < n) :
    ∑ a : Fin n, wave a ((k:ℝ)-m) = if k=m then (n:ℂ) else 0 := by
  have h : ((k:ℤ)-m).natAbs < n := by omega
  simpa [wave,Coupled.phase,sub_eq_zero] using mesh_sum h

def modulation (q : Bool → Fock Z → ℝ) (m : ℕ) (p : Fin n × Fin n) : Mat (Fock Z) :=
  diagonal fun i => wave p.1 (q false i - m) * wave p.2 (q true i - m)

omit [Fintype Z] in
theorem mod_entry (q : Bool → Fock Z → ℝ) (m : ℕ) (p : Fin n × Fin n) (i : Fock Z) :
    ‖modulation q m p i i‖ = 1 := by
  simp [modulation,wave_norm]

theorem modulation_norm (q : Bool → Fock Z → ℝ) (m : ℕ) (p : Fin n × Fin n) :
    ‖modulation q m p‖ = 1 := by
  have hh : (modulation q m p)ᴴ * modulation q m p = 1 := by
    rw [modulation,diagonal_conjTranspose,diagonal_mul_diagonal,← diagonal_one]
    congr 1
    funext i
    change star (_ * _ : ℂ) * _ = _
    rw [mul_comm,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
    simp [wave_norm]
  have he := l2_opNorm_conjTranspose_mul_self (modulation q m p)
  rw [hh,norm_one] at he
  nlinarith [norm_nonneg (modulation q m p)]

omit [Fintype T] [DecidableEq T] in
theorem modulation_based {q : Bool → Fock Z → ℝ}
    (hq : ∀ b, Based D.label s (Defect.levels (q b))) (m : ℕ) (p : Fin n × Fin n) :
    Based D.label s (modulation q m p) :=
  (hq false).joint_levels (hq true) (fun x y => wave p.1 (x-m) * wave p.2 (y-m))

end Embed.Layout

end Exciton
