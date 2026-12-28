module

public import Exciton.VortTile

/-! Partition the half-open pinned cube into congruent mesh cells. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex.Drift
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}


open MeasureTheory Filter Topology
variable {I : Type} [Fintype I] {g : I → Fin m} {u : I → ℝ} {F : (I → ℝ) → ℝ} {ε : ℝ}


def corner (m : ℕ) (g : I → Fin m) (i : I) := (g i).val / (m:ℝ)

def pixel (m : ℕ) (g : I → Fin m) :=
  Set.univ.pi (fun i => Set.Ico (corner m g i) (((g i).val+1:ℝ)/m))

omit [Fintype I] in
theorem corner_mem (hm : 0 < m) (g : I → Fin m) : corner m g ∈ cube I := by
  refine mem_cube.mpr fun i => ⟨by unfold corner; positivity,?_⟩
  rw [corner,div_lt_one (by positivity)]
  exact_mod_cast (g i).isLt

omit [Fintype I] in
theorem pixel_mem (hm : 0 < m) :
    u ∈ pixel m g ↔ ∀ i, (g i).val ≤ u i*(m:ℝ) ∧ u i*(m:ℝ) < (g i).val+1 := by
  have hp : 0 < (m:ℝ) := by positivity
  simp [pixel,Set.mem_pi,corner,div_le_iff₀ hp,lt_div_iff₀ hp]

omit [Fintype I] in
theorem pixel_sub (hm : 0 < m) (g : I → Fin m) : pixel m g ⊆ cube I := by
  intro u hu
  refine mem_cube.mpr fun i => ?_
  have hp : 0 < (m:ℝ) := by positivity
  have hx := (pixel_mem hm).mp hu i
  have hv : ((g i).val:ℝ)+1 ≤ m := by exact_mod_cast (g i).isLt
  constructor
  · exact nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans hx.1) hp
  exact (mul_lt_mul_iff_left₀ hp).mp (by rw [one_mul]; exact hx.2.trans_le hv)

omit [Fintype I] in
theorem pixel_unique (hm : 0 < m) (hu : u ∈ pixel m g) (i : I) :
    ⌊u i * (m:ℝ)⌋₊ = (g i).val := by
  have hx := (pixel_mem hm).mp hu i
  exact (Nat.floor_eq_iff ((Nat.cast_nonneg _).trans hx.1)).mpr hx

omit [Fintype I] in
theorem pixel_spread (I : Type) (hm : 0 < m) : (⋃ g : I → Fin m, pixel m g) = cube I := by
  apply Set.Subset.antisymm (Set.iUnion_subset (pixel_sub hm))
  intro u hu
  have hp : 0 < (m:ℝ) := by positivity
  have hn (i) := mul_nonneg (mem_cube.mp hu i).1 hp.le
  have hl (i) : ⌊u i * m⌋₊ < m :=
    (Nat.floor_lt (hn i)).mpr (mul_lt_of_lt_one_left hp (mem_cube.mp hu i).2)
  exact Set.mem_iUnion.mpr ⟨fun i => ⟨_,hl i⟩,(pixel_mem hm).mpr fun i =>
    ⟨Nat.floor_le (hn i),Nat.lt_floor_add_one _⟩⟩

omit [Fintype I] in
theorem pixel_apart (I : Type) (hm : 0 < m) :
    Pairwise (Function.onFun Disjoint (pixel (I:=I) m)) :=
  fun _ _ hn => Set.disjoint_left.mpr fun _ hg hh => hn
    (funext fun i => Fin.ext ((pixel_unique hm hg i).symm.trans (pixel_unique hm hh i)))

theorem pixel_meas (g : I → Fin m) : MeasurableSet (pixel m g) :=
  (measurableSet_pi (Set.countable_univ)).mpr (.inl fun _ _ => measurableSet_Ico)

theorem pixel_volume (hm : 0 < m) (g : I → Fin m) :
    MeasureTheory.volume.real (pixel m g) = 1/(m:ℝ)^Fintype.card I := by
  rw [measureReal_def,pixel,volume_pi_pi,ENNReal.toReal_prod]
  have he (i : I) : (((g i).val:ℝ)+1)/m - corner m g i = 1/(m:ℝ) := by
    rw [corner,add_div,add_sub_cancel_left]
  simp only [Real.volume_Ico,he,ENNReal.toReal_ofReal (by positivity : 0 ≤ 1/(m:ℝ)),
    prod_const,card_univ,div_pow,one_pow]

end Exciton.Boreas.Vortex.Drift
