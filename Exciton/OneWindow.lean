module

public import Exciton.CellSlope
public import Exciton.SingleTile
public import Exciton.Particle

/-! The charge and pair scales on one fixed periodic graph, uniformly through a whole filling interval. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Tile

open Torus Magnet Cold Embed
open scoped ComplexOrder ComplexConjugate
variable {ι : Type} [DecidableEq ι] [Fintype ι] {P N : ι → ℕ} [∀ i, NeZero (P i)] [∀ i, NeZero (N i)]
    {U t h ω : ℝ} (hu : 0 < U) (ht : 0 < t) (hp : ∀ i, 3 ≤ P i) (a : ι)

omit [∀ i, NeZero (P i)] in
theorem sparse_two (hp : ∀ i, 3 ≤ P i) (a : ι) (hh : 0 < h) (hs : h < t) :
    TwoValues (sparse P a t h) t h := by
  refine ⟨hh,hs,Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨e,rfl⟩
    unfold sparse
    split <;> simp
  intro x hx
  rcases (show x = t ∨ x = h from hx) with rfl|rfl
  · exact ⟨(0,a),by simp [sparse]⟩
  exact ⟨(tip (0,a),a),by simp [sparse,(split_origin hp a).symm]⟩

def Interior (ω : ℝ) (V m : ℕ) :=
  ω * V ≤ (m : ℝ) ∧ (m : ℝ) ≤ (1 - ω) * V

theorem Interior.fits {V m : ℕ} (h : Interior ω V m) (hw : 0 < ω) : m ≤ V := by
  have hm : (m:ℝ) ≤ V := by nlinarith [h.2,Nat.cast_nonneg (α:=ℝ) V]
  exact_mod_cast hm

include hu ht hp a in
theorem one_window (hw : 0 < ω) (hs : 1 < ω * Fintype.card (Point P)) :
    ∃ ν C ε : ℝ, 0 < ν ∧ 0 < C ∧ 0 < ε ∧
    ∀ (N : ι → ℕ) [∀ i, NeZero (N i)], (∀ i, 3 ≤ N i) →
    ∀ h : ℝ, |h| ≤ ε →
    let B := grid (repeatCell P N (sparse P a t h))
    let V := Fintype.card (Box P N)
    ∀ m, Interior ω V m →
      (∀ n r, n ≤ V → r ≤ V → OneParticle m n r → ν ≤ centeredCost B m n r U) ∧
      (∀ n, Interior ω V n →
        |groundEnergy B m U 0 0 - groundEnergy B n U 0 0| ≤ C*h^2*|(n:ℝ)-m|) ∧
      (∀ n, n ≤ V → groundEnergy B m U 0 0 - groundEnergy B n U 0 0 ≤ C*h^2*|(n:ℝ)-m|) ∧
      (∀ n r, Interior ω V n → r ≤ V →
        ν*|(n:ℝ)-r| - C*h^2*|(n:ℝ)-m| ≤ centeredCost B m n r U) := by
  have he : ((sparsePlan hu ht (split_origin hp a)).first:ℝ) < ω * Fintype.card (Point P) := by
    rw [one,Nat.cast_one]
    exact hs
  let A := loneTile hu ht hp a
  obtain ⟨ν,ε,hν,hε,hg⟩ := A.gap he
  obtain ⟨C,δ,hC,hδ,hs⟩ := A.pair he
  refine ⟨ν,C,min ε δ,hν,hC,lt_min hε hδ,?_⟩
  intro N _ hn h hh B V m hm
  have go := hg N hn m h (le_of_le_min_left hh) hm.1 hm.2
  have shift := hs N hn m h (le_of_le_min_right hh) hm.1 hm.2
  rw [lone_weights hu ht hp a] at go shift
  refine ⟨go.2.1,?_,shift,?_⟩
  · intro n hx
    have ht' := hs N hn n h (le_of_le_min_right hh) hx.1 hx.2 m (hm.fits hw)
    rw [lone_weights hu ht hp a,abs_sub_comm] at ht'
    exact abs_sub_le_iff.mpr ⟨shift n (hx.fits hw),ht'⟩
  · intro n r hx hr
    have ht' := (hg N hn n h (le_of_le_min_left hh) hx.1 hx.2).1 n r (hx.fits hw) hr
    rw [lone_weights hu ht hp a,sub_self,abs_zero,zero_add,abs_sub_comm (r:ℝ)] at ht'
    unfold centeredCost at ht' ⊢
    dsimp [B]
    linarith only [shift n (hx.fits hw),ht']


end Tile

end Exciton
