module

public import Exciton.Sea
public import Exciton.FrameUnits

/-! One-particle energy slices and the action of a spectral multiplier on a rectangular eigenspace. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Fermi

open Cold Weak Magnet Virtual Circuit Spread
open scoped ComplexOrder ComplexConjugate MatrixOrder Kronecker
variable {X I J E : Type} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype E] {g : Net X E} {L : Finset X}
    {x y z : X} {U t b γ a : ℝ} {A B C P : Mat I} {K M N : Mat (Finset X)} {H : Mat (Fock X)}


def slice (h : A.IsHermitian) (i : I) :=
  Embed.unitAt h.eigenvectorUnitary.val i i

theorem slice_adj (h : A.IsHermitian) (i : I) : (slice h i).IsHermitian :=
  Embed.unit_adj _ _ _

theorem slice_sum (h : A.IsHermitian) : ∑ i, slice h i = 1 := by
  unfold slice
  rw [Embed.unit_sum]
  exact Unitary.coe_mul_star_self _

theorem slice_left (h : A.IsHermitian) (i : I) :
    A * slice h i = h.eigenvalues i • slice h i := by
  let W := h.eigenvectorUnitary.val
  let d := fun i => (h.eigenvalues i:ℂ)
  have hw : Wᴴ * W = 1 := Unitary.coe_star_mul_self h.eigenvectorUnitary
  have he : diagonal d * Matrix.single i i (1:ℂ) = h.eigenvalues i • Matrix.single i i (1:ℂ) := by
    ext j k
    rw [diagonal_mul,Matrix.smul_apply,Complex.real_smul]
    by_cases hh : i = j
    · rw [← hh]
    simp [hh]
  have ha : A = W * diagonal d * Wᴴ := h.spectral_theorem
  change A * (W * _ * Wᴴ) = h.eigenvalues i • (W * _ * Wᴴ)
  conv_lhs => rw [ha]
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ Wᴴ,hw,
    Matrix.mul_one,Matrix.mul_assoc W,he,Matrix.mul_smul,Matrix.smul_mul]

theorem slice_right (h : A.IsHermitian) (i : I) :
    slice h i * A = h.eigenvalues i • slice h i := by
  simpa only [conjTranspose_mul,h.eq,(slice_adj _ _).eq,conjTranspose_smul,star_trivial] using
    congrArg Matrix.conjTranspose (slice_left h i)

theorem other_energy (h : A.IsHermitian) (he : A * B = a • B) (i : I)
    (hn : h.eigenvalues i ≠ a) : slice h i * B = 0 := by
  have ht : (h.eigenvalues i - a) • (slice h i * B) = 0 := by
    rw [sub_smul,← Matrix.smul_mul,← slice_right,Matrix.mul_assoc,he,Matrix.mul_smul,sub_self]
  exact (smul_eq_zero.mp ht).resolve_left (sub_ne_zero.mpr hn)

def pick (h : A.IsHermitian) (f : ℝ → ℝ) := ∑ i, f (h.eigenvalues i) • slice h i

theorem pick_adj (h : A.IsHermitian) (f : ℝ → ℝ) : (pick h f).IsHermitian := by
  simp [IsHermitian,pick,conjTranspose_sum,(slice_adj _ _).eq]

theorem pick_on (h : A.IsHermitian) (he : A * B = a • B) (f : ℝ → ℝ) :
    pick h f * B = f a • B := by
  have hu : f a • B = ∑ i, f a • (slice h i * B) := by
    rw [← Finset.smul_sum,← Finset.sum_mul,slice_sum,Matrix.one_mul]
  rw [hu,pick,Finset.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.smul_mul]
  by_cases hh : h.eigenvalues i = a
  · rw [hh]
  rw [other_energy h he i hh,smul_zero,smul_zero]

theorem on_slices (h : A.IsHermitian) (he : ∀ i, B * slice h i = C * slice h i) : B = C := by
  simpa only [← Finset.mul_sum,slice_sum,Matrix.mul_one] using
    Finset.sum_congr (s₁ := univ) rfl (fun i _ => he i)

end Fermi

end Exciton
