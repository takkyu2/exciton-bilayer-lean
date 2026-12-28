module

public import Exciton.Stream
public import Exciton.RowGraph

/-! Probe the initial charge. Only components reaching every time slice contribute. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Cascade

open Cold Magnet Virtual Circuit Defect Thermal Embed Expansion
open scoped ComplexOrder ComplexConjugate MatrixOrder
variable {I T ι : Type} [Fintype I] [DecidableEq I] [Fintype T] [DecidableEq T]
    [Fintype ι] [DecidableEq ι] {n d L : ℕ} {G : Links T ι}
    {A B X : Mat I} {M Q : Fin n → Mat I}

variable {V : (T → ℂ) → Mat I} {p : Fin n × T} {S : Finset (Fin n × T)}

variable {Q₀ : T → Mat I}

def signal (Q₀ : T → Mat I) (p : Fin (n+1) × T) := if p.1 = 0 then Q₀ p.2 else 0

omit [Fintype I] [DecidableEq I] in
theorem signal_sum (Q₀ : T → Mat I) (S : Finset (Fin (n+1) × T)) :
    ∑ p ∈ S, signal Q₀ p = ∑ a ∈ atTime S 0, Q₀ a := by
  rw [time_sum]
  simp [signal]

theorem probe_control [Nonempty I] (hv : Tame V L) (ℓ : Mat I →L[ℂ] ℂ)
    (Q₀ : T → Mat I) (p : Fin (n+1) × T) :
    Control (mixed (fun S : Finset (Fin (n+1) × T) => ℓ (signal Q₀ p * stream V (mask S))))
      univ (‖ℓ‖ * ∑ a, ‖Q₀ a‖) L := by
  intro I hi K hk hd
  have hs : ‖signal Q₀ p‖ ≤ ∑ a, ‖Q₀ a‖ := by
    unfold signal
    split
    · exact single_le_sum (f:=fun a => ‖Q₀ a‖) (fun _ _ => norm_nonneg _) (mem_univ _)
    rw [norm_zero]
    exact sum_nonneg fun _ _ => norm_nonneg _
  exact (hv.control (n+1) ℓ (signal Q₀ p) I hi K hk hd).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hs (norm_nonneg _)) (pow_nonneg (miss_pos _).le _))
        (pow_nonneg (small_pos _).le _))

omit [DecidableEq ι] in
theorem signal_bound [Nonempty I] (hd : G.Degree d) (hv : Tame V (span d)) (n : ℕ)
    (hQ : ∀ p : Fin (n+1) × T, ∀ S, p ∉ S → signal Q₀ p * stream V (mask S) = 0)
    (hz : ∀ S : Finset (Fin (n+1) × T), ∀ i ∈ S,
      (reach (root i) (step G) S).card < n+1 → ∀ U ⊆ S,
      (∑ a ∈ atTime (reach (root i) (step G) S) 0, Q₀ a) * stream V (mask U) = 0)
    (ℓ : Mat I →L[ℂ] ℂ) :
    ‖ℓ ((∑ a, Q₀ a) * (V (mask univ))^(n+1))‖ ≤
      ↑(n+1:ℕ) * Fintype.card T * (9 * (‖ℓ‖ * ∑ a, ‖Q₀ a‖) / 2^(n+1)) := by
  have h := marked_bound (r:=step G) (step_symm G) (n:=n+1)
    (f:=fun p S => ℓ (signal Q₀ p * stream V (mask S)))
    (fun p _ S _ hn => by rw [hQ p S hn,map_zero])
    (fun S _ i hi h U hu => by
      rw [← map_sum,← Matrix.sum_mul,signal_sum,hz S i hi h U hu,map_zero])
    (fun p _ => step_degree hd p)
    (fun p _ => probe_control hv ℓ Q₀ p) (by positivity)
  rw [← map_sum,← Matrix.sum_mul,signal_sum,stream_unit] at h
  simpa [atTime] using h

end Cascade

end Exciton
