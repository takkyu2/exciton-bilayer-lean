module

public import Exciton.Perimeter

/-! A short set of bonds misses a cut in each coordinate. Its seam field is an exact gradient. -/

@[expose] public section
noncomputable section
open Finset Matrix
open scoped ComplexConjugate Kronecker
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Torus
open Weak

variable {ι : Type} [DecidableEq ι] [Fintype ι] {P N : ι → ℕ}
    [∀ i, NeZero (P i)] [∀ i, NeZero (N i)]

def seam (S : ι → ℕ) (r : ι → ℝ) (e : Edge S) :=
  if (e.1 e.2).val + 1 = S e.2 then r e.2 else 0

omit [DecidableEq ι] [Fintype ι] in
@[simp] theorem seam_neg (S : ι → ℕ) (r : ι → ℝ) : seam S (-r) = -seam S r := by
  funext e
  simp only [Pi.neg_apply,seam]
  split <;> simp

omit [DecidableEq ι] [Fintype ι] in
@[simp] theorem seam_smul (S : ι → ℕ) (b : ℝ) (r : ι → ℝ) : seam S (b • r) = b • seam S r := by
  funext e
  simp [seam,mul_ite]

theorem twist {r : ι → ℝ} (hr : ∀ i, |r i| ≤ 1) :
    Twist (face P N) (seam (fun i => P i * N i) r) := by
  constructor
  · rintro ⟨x,i⟩ h
    exact ite_eq_right (fun he => h (mem_face.mpr (wrap x i he).1))
  · rintro ⟨x,i⟩ _
    unfold seam
    split
    · exact hr i
    simp

theorem jump {n k : ℕ} [NeZero n] (z : ZMod n) (hk : k < n) (hne : z.val ≠ k) (b : ℝ) :
    (if (z+1).val ≤ k then b else 0) - (if z.val ≤ k then b else 0) =
      if z.val + 1 = n then b else 0 := by
  rw [Plane.plus_one_val]
  have := z.val_lt
  split
  · next h => rw [ite_eq_left (Nat.zero_le k),ite_eq_right (show ¬z.val ≤ k by omega),sub_zero]
  · next h =>
      have h' : z.val + 1 ≤ k ↔ z.val ≤ k := by omega
      simp only [h',sub_self]

theorem exact_seam {n : ℕ} (w : Bond P N → ℝ) (hn : ∀ i, n ≤ N i) (r : ι → ℝ) :
    ExactOnSmall (grid w) (cell P N) (face P N) (seam (fun i => P i * N i) r) n := by
  intro D hD hs
  choose k hk hm using fun i => missing_level (hs.trans_le (hn i))
    (fun e => (cell P N e.1 i).val)
  let p (y : Point N) (i : ι) : ℝ := if (y i).val ≤ k i then r i else 0
  refine ⟨fun y => ∑ i, p y i, ?_⟩
  rintro ⟨x,i⟩ he
  have hb : P i ∣ (x i).val + 1 := mem_face.mp (hD he)
  change (∑ j, p (cell P N (tip (x,i))) j) - (∑ j, p (cell P N x) j) =
    if (x i).val + 1 = P i * N i then r i else 0
  rw [← sum_sub_distrib,sum_eq_single i]
  · unfold p
    rw [cell_succ,ite_eq_left hb]
    simp only [wrap_iff x i hb]
    exact jump _ (hk i) (hm i (x,i) he) _
  · intro j _ hj
    simp only [p,cell_ne x hj,sub_self]
  simp

end Torus
end Exciton
