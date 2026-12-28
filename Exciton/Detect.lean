module

public import Exciton.HalfShift

/-! At positive repulsion any ground eigenmatrix of the centered Hamiltonian is detected on the diagonal. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Magnet

open Cold
open scoped ComplexOrder ComplexConjugate Kronecker
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {A B C D K : Mat I} {V : Mat J} {v : J → ℂ} {r : ℝ}
open Spread Weak
variable {X E : Type} [Fintype X] [DecidableEq X] [Fintype E] {m : ℕ}
    {g : Net X E} {U e : ℝ} {M : Mat (Fixed X m)} {x y z : X} {a b : Fixed X m}
variable {s t : Finset X} {c : Fixed X (m+1)} {σ : X → ℂ}

variable {L : Finset X}
variable {F T : Mat (Finset X)} {v' : Fock X → ℂ}

theorem full_select (hg : ∀ x, Guards F (singleHop x x)) (s u : Finset X) :
    Guards F (diagonal fun i => if ∀ x ∈ u, (x ∈ i ↔ x ∈ s) then 1 else 0) := by
  induction u using Finset.induction_on with
  | empty =>
    convert Guards.unit F using 1
    ext i j
    by_cases h : i = j <;> simp [h,Matrix.one_apply]
  | @insert x u hx ih =>
    by_cases hs : x ∈ s
    · have ht := (hg x).mul ih
      rw [singleHop_diag,diagonal_mul_diagonal] at ht
      convert ht using 1
      congr 1
      funext i
      by_cases hi : x ∈ i <;> simp [hi,hs]
    have ht := ih.sub ((hg x).mul ih)
    rw [singleHop_diag,diagonal_mul_diagonal,diagonal_sub] at ht
    convert ht using 1
    congr 1
    funext i
    by_cases hi : x ∈ i <;> simp [hi,hs]

theorem coordinate (hg : ∀ x, Guards F (singleHop x x)) {w : Finset X → ℂ}
    (hw : F *ᵥ w = 0) (s : Finset X) (hs : w s ≠ 0) : F *ᵥ Pi.single s 1 = 0 := by
  have ht := full_select hg s univ w hw
  have he : (diagonal fun i : Finset X =>
      if ∀ x ∈ univ, (x ∈ i ↔ x ∈ s) then (1:ℂ) else 0) *ᵥ w = w s • Pi.single s 1 := by
    funext i
    rw [mulVec_diagonal,Pi.smul_apply]
    by_cases hi : i = s
    · subst i; simp
    have hn : ¬ ∀ x, (x ∈ i ↔ x ∈ s) := fun h => hi (Finset.ext h)
    simp [hn,Pi.single_eq_of_ne hi]
  rw [he,mulVec_smul] at ht
  exact (smul_eq_zero.mp ht).resolve_left hs

abbrev FirstAll (g : Net X E) (U : ℝ) (F : Mat (Finset X)) :=
  Ground (atHalf g U) (bottom (atHalf_hermitian g U)) F

theorem diag_rigid (hg : Proper g) (hu : 0 < U) (he : FirstAll g U F)
    (hc : F.IsHermitian) (hz : ∀ s, F s s = 0) : F = 0 := by
  obtain ⟨A,B,ha,hb,hab,rfl,he',_⟩ := signed_ground (atHalf_hermitian ..)
    (atHalf_generator hg U) hu.le hc he
  have ht := (he'.guards (atHalf_generator hg U) hu ha).1
  simp only [singleHop_adj] at ht
  have hdiag (s : Finset X) : A s s = B s s := sub_eq_zero.mp (hz s)
  have hn (s : Finset X) : A s s = 0 := by
    by_contra hh
    have hw : A *ᵥ (B *ᵥ Pi.single s 1) = 0 := by rw [mulVec_mulVec,hab,zero_mulVec]
    have hs : (B *ᵥ Pi.single s 1) s ≠ 0 := by rw [mulVec_single_one]; change B s s ≠ 0; rwa [← hdiag]
    have hk := coordinate ht hw s hs
    rw [mulVec_single_one] at hk
    exact hh (congrFun hk s)
  have hA : A = 0 := ha.trace_eq_zero_iff.mp (by simp [trace,hn])
  have hB : B = 0 := hb.trace_eq_zero_iff.mp (by simp [trace,← hdiag,hn])
  simp [hA,hB]

theorem no_off_diagonal (hg : Proper g) (hu : 0 < U) (he : FirstAll g U F)
    (hz : ∀ s, F s s = 0) : F = 0 := by
  have hd := he.adjoint (atHalf_generator hg U)
  have hr := (he.sub hd).smul Complex.I
  have ht : (Complex.I • (F-Fᴴ)).IsHermitian := by
    rw [IsHermitian,conjTranspose_smul,conjTranspose_sub,conjTranspose_conjTranspose,
      Complex.star_def,Complex.conj_I,neg_smul,← smul_neg,neg_sub]
  have hh := diag_rigid hg hu hr ht (fun s => by simp [hz])
  have hc : F.IsHermitian := (sub_eq_zero.mp
    ((smul_eq_zero.mp hh).resolve_left Complex.I_ne_zero)).symm
  exact diag_rigid hg hu he hc hz

end Magnet

end Exciton
