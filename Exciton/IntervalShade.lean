module

public import Exciton.MovingShade

/-! A single tilted heat layer is bounded by one instantaneous Hermitian trace. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Ribbon

open Embed Cold Virtual Magnet Circuit Thermal Cascade
open scoped ComplexOrder MatrixOrder ComplexConjugate
open Filter Topology
variable {I : Type} [Fintype I] [DecidableEq I]
    {A B C H S : Mat I} {k n m : ℕ} {b c u v τ : ℝ}

open Classical

def incSet (A H : Mat I) (m : ℕ) :=
  (range m).image (fun i : ℕ => sliver A H (dt m * i) m)

theorem take_prefix (A H : Mat I) (hi : n ≤ m) :
    exp ((dt m * n) • H) * exp ((dt m * n) • A) ∈ Board.words (incSet A H m) n := by
  induction n with
  | zero => simpa using (Board.zero (s:=incSet A H m))
  | succ n ih =>
    have h1 : (dt m * ↑(n+1:ℕ)) = dt m + dt m * ↑n := by push_cast; ring
    let u := dt m * n
    refine Board.succ.mpr ⟨sliver A H u m,mem_image_of_mem _ (mem_range.mpr hi),
      _,ih (by omega),?_⟩
    have he : exp (-(u • H)) * exp (u • H) = 1 := by
      rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _).neg_left,neg_add_cancel,exp_zero]
    rw [h1,sliver,add_smul,add_smul,Matrix.exp_add_of_commute _ _
      (((Commute.refl H).smul_left _).smul_right _),Matrix.exp_add_of_commute _ _
      (((Commute.refl A).smul_left _).smul_right _)]
    change _ * (exp (u • H) * exp (u • A)) = _
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (exp (-(u • H))),he,Matrix.one_mul]

theorem choose_step (A H : Mat I) (hk : 0 < k) (hm : 0 < m) :
    ∃ u ∈ Set.Icc (0:ℝ) 1, shade k (exp H * exp A) ≤ shade (k*m) (sliver A H u m) := by
  have hw := take_prefix A H (le_refl m)
  rw [dt,inv_mul_cancel₀ (by positivity : (m:ℝ) ≠ 0),one_smul,one_smul] at hw
  have hne : (incSet A H m).Nonempty := ⟨_,mem_image_of_mem _ (mem_range.mpr hm)⟩
  obtain ⟨B,hB,hh⟩ := exists_max_image _ (shade (k*m)) hne
  have hb := shade_product hk hm hw hh
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hB
  refine ⟨_,⟨by unfold dt; positivity,?_⟩,hb⟩
  rw [dt,inv_mul_le_iff₀ (by positivity : (0:ℝ) < m),mul_one]
  exact_mod_cast (mem_range.mp hj).le

theorem push_shade [Nonempty I] (hk : 0 < k)
    (hh : ∀ u ∈ Set.Icc (0:ℝ) 1, (exp (((k+k:ℕ):ℝ) • symmPart (pushed A H u))).trace.re ≤ b) :
    shade k (exp H * exp A) ≤ b := by
  have hh' (m : ℕ) : ∃ u ∈ Set.Icc (0:ℝ) 1, 0 < m →
      shade k (exp H * exp A) ≤ shade (k*m) (sliver A H u m) := by
    by_cases hm : 0 < m
    · obtain ⟨u,hu,he⟩ := choose_step A H hk hm
      exact ⟨u,hu,fun _ => he⟩
    exact ⟨0,⟨le_rfl,zero_le_one⟩,fun hv => (hm hv).elim⟩
  choose x hx he using hh'
  let ω : Ultrafilter ℕ := Ultrafilter.of atTop
  have hω : (ω:Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hs : ↑(Ultrafilter.map x ω) ≤ 𝓟 (Set.Icc (0:ℝ) 1) := by
    rw [Ultrafilter.coe_map,le_principal_iff,Filter.mem_map]
    exact Eventually.of_forall hx
  obtain ⟨u,hu,ht⟩ := isCompact_Icc.ultrafilter_le_nhds _ hs
  rw [Ultrafilter.coe_map] at ht
  have hv : Tendsto x (ω:Filter ℕ) (𝓝 u) := ht
  refine le_trans (ge_of_tendsto (moment_limit hω (sliver_germ hω A H hv) k) ?_) (hh u hu)
  exact ((eventually_gt_atTop (0:ℕ)).filter_mono hω).mono he

end Ribbon

end Exciton
