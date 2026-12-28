module

public import Exciton.Rate
public import Exciton.Return

/-! Canonical spectral isolation for both imbalanced fillings in the interacting weakly connected array. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton.Cold
set_option backward.isDefEq.respectTransparency false

open Filter Topology Orbital Weak Torus Torus.Plateau
variable {X E : Type} [Fintype X] [DecidableEq X] [Fintype E]
    {V : Matrix (Fock X) (Space X) ℂ} {d : Pairing X} {g : Net X E}

theorem rows_orth (hr : Rotation d V) (m : ℕ) :
    rows m V * (rows m V)ᴴ = 1 := by
  have hh := hr.compress Through.one m
  rw [Matrix.mul_one] at hh
  rw [← hh]
  ext i j
  simp [block,Matrix.one_apply,(embed_inj _).eq_iff]

theorem centered_rows (hr : Rotation d V) (hg : Proper g) (U : ℝ) :
    Through (rows (headCount d) V) (-H g (headCount d) U 0 0 + offset d • (1:Mat _))
      (centered d g U 0 0) := by
  let W := rows (headCount d) V
  have hw : W * select d 0 = W := by
    rw [← hr.rows_left,← Matrix.mul_assoc,rows_orth hr,Matrix.one_mul]
  have ht := hr.canonical hg U 1 0 0
  rw [neg_smul,one_smul,one_smul] at ht
  have he := ht.add ((Through.one (V := W)).real (offset d))
  rw [Through] at he
  have hm := congrArg (fun Y : Matrix (Sector X (headCount d)) (Space X) ℂ => Y * select d 0) he
  change Through W _ _
  rw [Matrix.mul_assoc,hw,Matrix.mul_assoc,shift_through,← Matrix.mul_assoc,hw] at hm
  exact hm

variable {ι : Type} [DecidableEq ι] [Fintype ι] {p q : ℕ} [NeZero q]
    {N : ι → ℕ} [∀ i, NeZero (N i)] {h U : ℝ}

theorem actual_center (a : ι) (ha : 2*p ≠ q) (N : ι → ℕ) [∀ i, NeZero (N i)]
    (h U : ℝ) :
    bare a ha N h U = centered (pairing a ha N).pairs (array a p q N h) U 0 0 := by
  rw [centered_split (fixed_strong (N := N) (A := 0) (B := 0) a ha h (by simp) (by simp)),bare,model,links]
  simpa only [Complex.ofReal_zero,zero_smul] using!
    congrArg (freeGen (pairing a ha N).pairs + ·)
      (drive_real (pairing a ha N) (array a p q N h) (axial a) U 0 0 0)

theorem onsite_gap (a : ι) (ha : 2*p ≠ q)
    (hi : Fintype.card ι ≤ 3) (hh : |h| ≤ scale) (hu : |U| ≤ scale) :
    Gap (bare a ha N h U) := by
  let d := (pairing a ha N).pairs
  have hg := ((small_array a ha N hi hh hu).mild (within_zero _) d).gap
    (show 0 < (1:ℝ) by norm_num) (z := 0) (by intro b; norm_num) d
  simpa only [shifted,source,couple_zero_left,diagonal_zero,smul_zero,add_zero] using! hg

theorem array_minimum (a : ι) (hpq : p < q) (ha : 2*p ≠ q)
    (hn : ∀ i, 3 ≤ N i) (hi : Fintype.card ι ≤ 3)
    (hh : |h| ≤ scale) (hu : |U| ≤ scale)
    (hK : (bare a ha N h U).IsHermitian) :
    bottom (H_hermitian (array a p q N h) (filling p N) U 0 0) =
      bottom hK.neg + offset (pairing a ha N).pairs := by
  let d := (pairing a ha N).pairs
  let _ := fixed_nonempty (filling_lt a hpq N).le
  have hg : Proper (array a p q N h) :=
    proper (fun i => (hn i).trans (Nat.le_mul_of_pos_left _ (NeZero.pos _))) _
  apply compare_ground (d := d) hK
  · intro β
    rw [actual_center,← head_eq a hpq ha N,centered_partition hg]
    rfl
  filter_upwards [eventually_ge_atTop (2000:ℝ),eventually_coldEnough
    (4 * Fintype.card (Box (period a q) N))] with β hb hc
  exact (stable_model (small_array a ha N hi hh hu) (within_zero _) hb d).selection hc

theorem array_isolated (a : ι) (hpq : p < q) (ha : 2*p ≠ q)
    (hn : ∀ i, 3 ≤ N i) (hi : Fintype.card ι ≤ 3)
    (hh : |h| ≤ scale) (hu : |U| ≤ scale) :
    Isolated (H_hermitian (array a p q N h) (filling p N) U 0 0) (1/2000) := by
  let d := (pairing a ha N).pairs
  have hk : (bare a ha N h U).IsHermitian := model_adj _ _ _ _ _ _
  have hg : Proper (array a p q N h) :=
    proper (fun i => (hn i).trans (Nat.le_mul_of_pos_left _ (NeZero.pos _))) _
  obtain ⟨V,hr⟩ := rotation d
  refine isolation hk.neg (onsite_gap a ha hi hh hu) _ (rows_orth hr (filling p N))
    (offset d) ?_ (array_minimum a hpq ha hn hi hh hu hk)
  rw [actual_center,← head_eq a hpq ha N]
  exact centered_rows hr hg U

theorem array_excitation (a : ι) (hpq : p < q) (ha : 2*p ≠ q)
    (hn : ∀ i, 3 ≤ N i) (hi : Fintype.card ι ≤ 3)
    (hh : |h| ≤ scale) (hu : |U| ≤ scale) :
    let H₀ := H_hermitian (array a p q N h) (filling p N) U 0 0
    ∃ i, H₀.eigenvalues i = bottom H₀ ∧
      ∀ j, i ≠ j → bottom H₀ + 1/2000 ≤ H₀.eigenvalues j := by
  let _ := fixed_nonempty (filling_lt a hpq N).le
  obtain ⟨i,hi'⟩ := (lowest (H_hermitian (array a p q N h) (filling p N) U 0 0)).1
  exact ⟨i,hi',fun j hij => le_of_not_gt fun h' =>
    hij (array_isolated a hpq ha hn hi hh hu i j (by rw [hi']; norm_num) h')⟩

end Exciton.Cold
