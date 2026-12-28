module

public import Exciton.Translate

/-! Uniform two-parameter stability of the full-space minimum in the periodic insulator. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton.Cold
set_option backward.isDefEq.respectTransparency false

open Filter Topology Orbital Weak Torus Torus.Plateau
open scoped ComplexOrder ComplexConjugate
variable {X E : Type} [Fintype X] [DecidableEq X] [Fintype E]
    {g : Net X E} {d : Pairing X} {u : Tilt} {K : Op (Mode X)}
    {β U : ℝ} {m n r : ℕ} {W : Matrix (Fock X) (Space X) ℂ}

def chemical (d : Pairing X) (K : Op (Mode X)) (u : Tilt) :=
  K + source d (atReal u)

omit [Fintype X] in
theorem chemical_hermitian (hk : K.IsHermitian) (d : Pairing X) (u : Tilt) :
    (chemical d K u).IsHermitian := by
  apply hk.add
  ext i j
  by_cases h : i = j
  · subst j; simp [source,atReal,couple]
  simp [source,h,Ne.symm h]

theorem heat_chemical (hm : Moves d K 0) (u : Tilt) (β : ℝ) :
    exp (β • chemical d K u) = exp (source d (atReal (β • u))) * exp (β • K) := by
  have hs : β • source d (atReal u) = source d (atReal (β • u)) := by
    rw [source,source,← diagonal_smul]
    congr 1
    funext i
    simp only [couple,atReal,Pi.smul_apply,smul_eq_mul,Complex.real_smul,Complex.ofReal_mul]
    ring
  rw [chemical,smul_add,add_comm,Matrix.exp_add_of_commute _ _
    (((source_comm hm _).symm.smul_left β).smul_right β),hs]

theorem weights_chemical (hm : Moves d K 0) (u : Tilt) (β : ℝ) :
    weights (chemical d K u) β = reweight (qsum d) (weights K β) (β • u) := by
  funext i
  rw [weights,heat_chemical hm,source,exp_entries,diag_apply,diagonal_mul]; rfl

variable {ι : Type} [DecidableEq ι] [Fintype ι] {p q : ℕ} [NeZero q]
    {N : ι → ℕ} [∀ i, NeZero (N i)] {h : ℝ}

theorem chem_minimum (a : ι) (hpq : p < q) (ha : 2*p ≠ q)
    (hn : ∀ i, 3 ≤ N i) (hi : Fintype.card ι ≤ 3)
    (hh : |h| ≤ scale) (hu : |U| ≤ scale)
    (hw : ∀ b, |u b| ≤ 98/100)
    (hK : (chemical (pairing a ha N).pairs (bare a ha N h U) u).IsHermitian) :
    bottom (H_hermitian (array a p q N h) (filling p N) U 0 0) =
      bottom hK.neg + offset (pairing a ha N).pairs := by
  let d := (pairing a ha N).pairs
  let _ := fixed_nonempty (filling_lt a hpq N).le
  have hg : Proper (array a p q N h) :=
    proper (fun i => (hn i).trans (Nat.le_mul_of_pos_left _ (NeZero.pos _))) _
  have hm : Moves d (bare a ha N h U) 0 := model_moves _ _ _ _ _ _ _ _
  apply compare_ground (d := d) hK
  · intro β
    rw [← selected_trace]
    change selected _ (weights (chemical d (bare a ha N h U) u) β) = _
    rw [weights_chemical hm,reweight_selected,weights,selected_trace,actual_center,
      ← head_eq a hpq ha N,centered_partition hg]
    rfl
  have ht : Tendsto (fun β : ℝ => β/100) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  filter_upwards [eventually_ge_atTop (200000:ℝ), ht.eventually (eventually_coldEnough
    (4 * Fintype.card (Box (period a q) N)))] with β hb hc
  rw [weights_chemical hm]
  have hs := stable_model (small_array a ha N hi hh hu) (within_zero _) (β := β) (by linarith) d
  refine (hs.translate (by linarith) ?_).selection hc
  intro b
  rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (by linarith : 0 < β)]
  exact (mul_le_mul_of_nonneg_left (hw b) (by linarith : 0 ≤ β)).trans_eq (by ring)

end Exciton.Cold
