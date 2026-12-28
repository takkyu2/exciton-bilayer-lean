module

public import Exciton.VortColor

/-! The half-open unit boxes indexed by integer vectors tile the pinned potential space. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}

open MeasureTheory Filter Topology

variable {I : Type} [Fintype I] {y : I → ℝ} {k : I → ℤ} {f : (I → ℝ) → ℝ}


def cube (I : Type) := Set.univ.pi (fun _ : I => Set.Ico (0:ℝ) 1)

def cell (k : I → ℤ) := Set.univ.pi (fun i => Set.Ico (k i:ℝ) (k i+1))

def includeZ (k : I → ℤ) := fun i => (k i : ℝ)

omit [Fintype I] in
theorem mem_cube : y ∈ cube I ↔ ∀ i, 0 ≤ y i ∧ y i < 1 := by simp [cube,Set.mem_pi]

omit [Fintype I] in
theorem mem_cell : y ∈ cell k ↔ ∀ i, ⌊y i⌋ = k i := by
  simp [cell,Set.mem_pi,Int.floor_eq_iff]

omit [Fintype I] in
theorem cell_cover (I : Type) : (⋃ k : I → ℤ, cell k) = Set.univ := by
  rw [Set.eq_univ_iff_forall]
  exact fun y => Set.mem_iUnion.mpr ⟨fun i => ⌊y i⌋,mem_cell.mpr fun _ => rfl⟩

omit [Fintype I] in
theorem cell_disjoint (I : Type) : Pairwise (Function.onFun Disjoint (cell (I:=I))) := by
  intro k j h
  exact Set.disjoint_left.mpr fun _ hx hy => h (funext fun i =>
    ((mem_cell.mp hx) i).symm.trans ((mem_cell.mp hy) i))

omit [Fintype I] in
theorem pre_cell (k : I → ℤ) : (fun y => y + includeZ k) ⁻¹' cell k = cube I := by
  ext y
  simp only [Set.mem_preimage,mem_cell,Pi.add_apply,includeZ,Int.floor_add_intCast,mem_cube]
  simp [Int.floor_eq_iff]

theorem cube_meas (I : Type) [Fintype I] : MeasurableSet (cube I) :=
  (measurableSet_pi (Set.countable_univ)).mpr (.inl fun _ _ => measurableSet_Ico)

theorem cell_meas (k : I → ℤ) : MeasurableSet (cell k) :=
  (measurableSet_pi (Set.countable_univ)).mpr (.inl fun _ _ => measurableSet_Ico)

theorem cube_int (h : Continuous f) : IntegrableOn f (cube I) := by
  refine (h.integrableOn_Icc (a:=0) (b:=1)).mono_set fun x hx => ?_
  exact ⟨fun i => (mem_cube.mp hx i).1,fun i => (mem_cube.mp hx i).2.le⟩

theorem cell_int (h : Continuous f) (k : I → ℤ) : IntegrableOn f (cell k) := by
  refine (h.integrableOn_Icc (a:=includeZ k) (b:=includeZ k+1)).mono_set fun x hx => ?_
  have he (i) := Int.floor_eq_iff.mp (mem_cell.mp hx i)
  exact ⟨fun i => (he i).1,fun i => (he i).2.le⟩

theorem cell_shift (f : (I → ℝ) → ℝ) (k : I → ℤ) :
    (∫ t in cube I, f (t+includeZ k)) = ∫ t in cell k, f t := by
  rw [← integral_indicator (cell_meas k),← integral_indicator (cube_meas I),
    ← integral_add_right_eq_self ((cell k).indicator f) (includeZ k)]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  have he : t+includeZ k ∈ cell k ↔ t ∈ cube I :=
    Set.ext_iff.mp (pre_cell k) t
  change _ = (cell k).indicator f (t+includeZ k)
  by_cases hh : t ∈ cube I
  · rw [Set.indicator_of_mem hh,Set.indicator_of_mem (he.mpr hh)]
  · rw [Set.indicator_of_notMem hh,Set.indicator_of_notMem (mt he.mp hh)]

theorem tiled (hf : Continuous f) (hn : ∀ y, 0 ≤ f y)
    (hs : Summable (fun k => ∫ y in cube I, f (y+includeZ k))) :
    (∑' k, ∫ y in cube I, f (y+includeZ k)) = ∫ y, f y := by
  simp_rw [cell_shift f] at hs ⊢
  have hi := integrableOn_iUnion_of_summable_integral_norm (cell_int hf)
    (by simpa only [Real.norm_eq_abs,abs_of_nonneg (hn _)] using hs)
  have ht := integral_iUnion cell_meas (cell_disjoint I) hi
  simpa only [cell_cover,setIntegral_univ] using ht.symm

end Exciton.Boreas.Vortex
