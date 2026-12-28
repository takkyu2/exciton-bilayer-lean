module

public import Exciton.Array
public import Exciton.Split

/-! Exact gapped reference and remaining interaction at the specified rational density. -/

@[expose] public section
noncomputable section
open Finset Matrix
open scoped ComplexConjugate Kronecker
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Torus
open Weak

namespace Plateau
open Orbital NormedSpace
variable {ι : Type} [DecidableEq ι] [Fintype ι] {p q : ℕ} [NeZero q]
    {N : ι → ℕ} [∀ i, NeZero (N i)]

def array (a : ι) (p q : ℕ) [NeZero q] (N : ι → ℕ) [∀ i, NeZero (N i)] (h : ℝ) :=
  grid (repeatCell (period a q) N (pattern a p q 2 h))

def axial {X : Type} (a : ι) (x : X) := (x,a)

theorem array_iff (a : ι) (ha : 2*p ≠ q) (x : Box (period a q) N) (i : ι) :
    (x,i) ∈ (pairing a ha N).start.image (axial a) ↔
      strong a p q (within (period a q) N x,i) := by
  by_cases hi : i = a
  · subst i
    simp [pairing,axial,start_iff]
  simp [axial,hi,Ne.symm hi,strong]

theorem weak_value (a : ι) (ha : 2*p ≠ q) (h : ℝ) {e : Bond (period a q) N}
    (he : e ∈ weakSet (pairing a ha N) (axial a)) : (array a p q N h).amp e = h := by
  obtain ⟨x,i⟩ := e
  exact ite_eq_right fun hs => (mem_sdiff.mp he).2 ((array_iff a ha x i).mpr hs)

theorem start_inside (a : ι) (ha : 2*p ≠ q) (x : Box (period a q) N)
    (hx : x ∈ (pairing a ha N).start) :
    (x,a) ∉ face (period a q) N := by
  have h₀ := ((start_iff a x).mp hx).2.1
  intro he
  have ht := (boundary_iff x a).mp (mem_face.mp he)
  have hh := ht.trans (period_axis a q)
  have := count_lt ha
  change (within (period a q) N x a).val < _ at h₀
  omega

theorem fixed_strong (a : ι) (ha : 2*p ≠ q) (h : ℝ) {A B : Bond (period a q) N → ℝ}
    (hA : ∀ e ∉ face (period a q) N, A e = 0) (hB : ∀ e ∉ face (period a q) N, B e = 0) :
    FixedBonds (array a p q N h) (pairing a ha N) (axial a) A B := by
  refine ⟨fun _ _ he => (Prod.mk.inj he).1,?_⟩
  intro x hx
  have hn := start_inside a ha x hx
  exact ⟨rfl,rfl,ite_eq_left ((start_iff a x).mp hx),hA _ hn,hB _ hn⟩

def remaining (a : ι) (ha : 2*p ≠ q) (h U : ℝ) (A B : Bond (period a q) N → ℝ) :=
  perturb (array a p q N h) (pairing a ha N) (axial a) U A B

theorem formula (a : ι) (hpq : p < q) (ha : 2*p ≠ q) (hn : ∀ i, 3 ≤ N i)
    (h U β : ℝ) (A B : Bond (period a q) N → ℝ)
    (hA : ∀ e ∉ face (period a q) N, A e = 0) (hB : ∀ e ∉ face (period a q) N, B e = 0)
    (x y : Box (period a q) N) :
    let d := (pairing a ha N).pairs
    let W := fun F => exp (β • (freeGen d + remaining a ha h U A F))
    traceAt d 0 (W B) = (Real.exp (β*offset d):ℂ) *
       Z (array a p q N h) (filling p N) U β A B ∧
      G (array a p q N h) (filling p N) U β A x y =
        traceAt d 0 (W A * Orbital.insertion d x y) / traceAt d 0 (W A) := by
  have hg : Proper (array a p q N h) :=
    proper (fun i => (hn i).trans (Nat.le_mul_of_pos_left _ (NeZero.pos _))) _
  dsimp only [remaining]
  rw [← centered_split (fixed_strong a ha h hA hB),← centered_split (fixed_strong a ha h hA hA),
    ← head_eq a hpq ha N]
  exact ⟨centered_partition hg _ U β A B,centered_G hg _ U β A x y⟩

end Plateau
end Torus
end Exciton
