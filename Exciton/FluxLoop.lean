module

public import Exciton.TaggedEdge
public import Exciton.LocalPair

/-! The CAR bracket around a cycle detects the full flux at any nonempty proper filling. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Winding

open Filter Topology Spread Weak
open scoped ContDiff ComplexOrder ComplexConjugate Kronecker
variable {X E : Type} [Fintype X] [DecidableEq X] [Fintype E] {g : Net X E}
    {m : ℕ} {U β : ℝ} {A : E → ℝ} {x y z : X}
variable {a b : ℝ}

theorem relay (h : retain g m U β A (fun s => mark a s • O m x y))
    (k : retain g m U β A (fun s => mark b s • O m y z)) :
    retain g m U β A (fun s => mark (a+b) s •
      (O m x z - (if x = z then O m y y else 0))) := by
  unfold retain at *
  have hl := (h.mul k).sub (k.mul h) (path_smooth ..)
  have he (s : ℝ) :
      mark a s • O m x y * mark b s • O m y z - mark b s • O m y z * mark a s • O m x y =
        mark (a+b) s • (O m x z - (if x = z then O m y y else 0)) := by
    rw [mark_add,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,smul_smul,
      mul_comm (mark b s),← smul_sub]
    congr 1
    exact (lie m x y y z).trans (by simp)
  simp only [he] at hl
  exact hl

theorem unequal (hm : 0 < m) (hv : m < Fintype.card X) (hxy : x ≠ y) :
    O m x x - O m y y ≠ 0 := by
  obtain ⟨s,hs,he⟩ := exists_subset_card_eq (show m - 1 ≤ ((univ.erase y).erase x).card by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hxy,mem_univ _⟩),card_erase_of_mem (mem_univ _),
      card_univ]; omega)
  have hx : x ∉ s := fun h => notMem_erase _ _ (hs h)
  have hy : y ∉ s := fun h => notMem_erase _ _ (mem_erase.mp (hs h)).2
  let i : Fixed X m := ⟨insert x s,by rw [card_insert_of_notMem hx,he]; omega⟩
  intro hz
  have ht : (O m x x - O m y y) i i = 0 := by rw [hz]; rfl
  simp [i,O_diag,hxy.symm,hy] at ht

theorem square_pos (hm : 0 < m) (hv : m < Fintype.card X) (hxy : x ≠ y)
    (g : Net X E) (U β : ℝ) (A : E → ℝ) :
    0 < (exp (β • path g m U A 0) * ((O m x x - O m y y) * (O m x x - O m y y))).trace := by
  let M := O m x x - O m y y
  have he : M * 1 * Mᴴ = M * M := by simp [M]
  have hp : (β • path g m U A 0).IsHermitian := by simp [IsHermitian,path]
  have ho : (1 : Mat (Fixed X m)).PosDef := Matrix.PosDef.one
  have h := Magnet.trace_strict (exp_positive hp) (ho.posSemidef.mul_mul_conjTranspose_same M)
    (Magnet.sandwich_ne ho (unequal hm hv hxy))
  rw [he] at h
  exact h

theorem mark_deriv (a : ℝ) : HasDerivAt (mark a) (a * Complex.I) 0 := by
  have h := ((((Complex.ofRealCLM.hasFDerivAt (x:=(0:ℝ))).comp_hasDerivAt (0:ℝ)
    (hasDerivAt_id' (0:ℝ))).mul_const (a:ℂ)).mul_const Complex.I).cexp
  simpa [mark] using! h

end Winding

end Exciton
