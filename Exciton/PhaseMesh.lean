module

public import Exciton.PulseWait

/-! Exact finite angular quadrature by root of unity cancellation, without a continuum measure hypothesis. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Coupled

open Cold Weak Magnet Virtual Circuit
open scoped ComplexOrder ComplexConjugate MatrixOrder Kronecker
variable {n k m : ℕ} {t s b c u : ℝ} {z w : ℂ}

open Thermal Defect
variable {v g : ℝ}

variable {I : Type} [Fintype I] [DecidableEq I]
  {A B D H P Q V : Mat I} {r a : ℝ}

variable {κ ε : ℝ}
open Fermi

variable {J K : Mat (Pair n)} {L : List (Letter × ℝ)}

def mesh (m : ℕ) (j : Fin m) : ℂ := (j.val:ℂ) * (2 * Real.pi / m)

theorem real_mesh (m : ℕ) (j : Fin m) : (mesh m j).im = 0 := by
  simp [mesh]

theorem mesh_sum {q : ℤ} (hq : q.natAbs < m) :
    ∑ j, phase (mesh m j) q = if q=0 then (m:ℂ) else 0 := by
  by_cases he : q=0
  · subst q; simp [phase]
  let v := (2*(Real.pi:ℂ)*Complex.I)
  let a : ℂ := Complex.exp ((q:ℂ)/m * v)
  have hm : (m:ℂ) ≠ 0 := by exact_mod_cast (show (m:ℕ) ≠ 0 by omega)
  have hv : v ≠ 0 := by
    unfold v
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  have ha : a ≠ 1 := by
    intro h
    obtain ⟨k,hk⟩ := Complex.exp_eq_one_iff.mp h
    have hd : (m:ℤ) ∣ q := by
      have ht : (q:ℂ)/m = k := mul_right_cancel₀ hv hk
      exact ⟨k,by exact_mod_cast (show (q:ℂ) = m*k by rw [(div_eq_iff hm).mp ht,mul_comm])⟩
    exact he (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by simpa using hq))
  have ht : a^m = 1 := by
    rw [show a=Complex.exp ((q:ℂ)/m * v) from rfl,← Complex.exp_nat_mul]
    exact Complex.exp_eq_one_iff.mpr ⟨q,by change _ = _ * v; field_simp⟩
  have hp (j : Fin m) : phase (mesh m j) q = a ^ j.val := by
    unfold a phase mesh v
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  simp only [hp,ite_eq_right he]
  rw [Fin.sum_univ_eq_sum_range (fun i => a^i)]
  exact (mul_eq_zero.mp ((geom_sum_mul a m).trans (sub_eq_zero.mpr ht))).resolve_right (sub_ne_zero.mpr ha)

theorem rotor_sum (n : ℕ) (κ : ℝ) (hm : 2*n < m) :
    ∑ j, rotor n κ (mesh m j) = (m:ℂ) • 1 := by
  unfold rotor
  rw [sum_comm]
  have hh (p : ℤ) (hp : p ∈ spanOf n) : (-p).natAbs < m := by
    have he := mem_Icc.mp hp
    omega
  rw [sum_eq_single 0]
  · rw [← sum_smul,mesh_sum (by simp; omega),wave_zero]; simp
  · intro p hp he
    rw [← sum_smul,mesh_sum (hh p hp),ite_eq_right (neg_ne_zero.mpr he),zero_smul]
  simp [spanOf]

end Coupled

end Exciton
