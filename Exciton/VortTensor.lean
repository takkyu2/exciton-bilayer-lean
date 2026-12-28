module

public import Exciton.VortAngle
public import Exciton.SunExact

/-! Finite products of nonnegative sums over dependent countable alphabets. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}


open Filter Topology

omit [DecidableEq ι] in
theorem tensor_nonneg {J : ι → Type} (f : ∀ i, J i → ℝ) {a : ι → ℝ}
    (hf : ∀ i j, 0 ≤ f i j) (hs : ∀ i, HasSum (f i) (a i)) :
    HasSum (fun z : ∀ i, J i => ∏ i, f i (z i)) (∏ i, a i) := by
  classical
  refine hasSum_of_isLUB_of_nonneg _ (fun z => prod_nonneg fun i _ => hf i _) ⟨?_,?_⟩
  · rintro _ ⟨s,rfl⟩
    let t (i : ι) := s.image (fun z => z i)
    have he : s ⊆ Fintype.piFinset t :=
      fun z hz => Fintype.mem_piFinset.mpr fun i => mem_image_of_mem _ hz
    refine (sum_le_sum_of_subset_of_nonneg he (fun z _ _ =>
      prod_nonneg fun i _ => hf i _)).trans ?_
    rw [← prod_univ_sum t f]
    exact prod_le_prod₀ (fun i _ => sum_nonneg fun j _ => hf i j) fun i _ =>
      ((hs i).summable.sum_le_tsum _ (fun j _ => hf i j)).trans (hs i).tsum_eq.le
  intro b hb
  have hr (i : ι) : Tendsto (fun t : ∀ i, Finset (J i) => t i) atTop atTop := by
    refine tendsto_atTop_finset_of_monotone (fun _ _ h => h i) fun j => ?_
    exact ⟨Function.update (fun _ => ∅) i {j},by simp⟩
  have ht : Tendsto (fun t : ∀ i, Finset (J i) => ∏ i, ∑ j ∈ t i, f i j)
      atTop (𝓝 (∏ i, a i)) :=
    tendsto_finsetProd univ fun i _ => (hs i).comp (hr i)
  refine le_of_tendsto ht (Eventually.of_forall fun t => ?_)
  rw [prod_univ_sum]
  exact hb ⟨_,rfl⟩

end Exciton.Boreas.Vortex
