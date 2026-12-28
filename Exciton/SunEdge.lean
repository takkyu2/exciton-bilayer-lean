module

public import Exciton.SunSlices

/-! A finite sum of one-sided series and uniform bounds on its derivatives. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Solis
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Filter Topology Real
variable {R L h x y t a b c u v d δ : ℝ} {n m : ℕ}


def outside (n : ℕ) := insert n (core n)

theorem outside_iff (hn : 0 < n) : m ∈ outside n ↔ 0 < m ∧ m ≤ n := by
  rw [outside,mem_insert,core_iff]
  omega

def flank (n : ℕ) (f : ℕ → ℕ → ℝ → ℝ) (y : ℝ) :=
  ∑ m ∈ outside n, series (f m) y

def edge (R h : ℝ) (n : ℕ) := flank n (part R h n)
def edgeD (R h : ℝ) (n : ℕ) := flank n (partD R h n)
def edgeH (R h : ℝ) (n : ℕ) := flank n (partH R h n)

def toll (R d : ℝ) (n : ℕ) := (n+1:ℝ) * (2*tax R d)

theorem toll_nn (R d : ℝ) (n : ℕ) : 0 ≤ toll R d n := by
  have ht := tax_pos R d
  unfold toll
  positivity

theorem edge_nn (R h : ℝ) (n : ℕ) (y : ℝ) : 0 ≤ edge R h n y := by
  unfold edge flank series
  exact sum_nonneg fun _ _ => tsum_nonneg fun _ => part_pos ..

theorem Fine.cap_sum (q : Fine R h n d x) {f : ℕ → ℕ → ℝ → ℝ}
    (ht : ∀ m, 0 < m → m ≤ n → TailBound (f m) R d) (hy : -1 < y) :
    |flank n f y| ≤ toll R d n := by
  have he : outside n ⊆ range (n+1) := fun i hi =>
    mem_range.mpr (Nat.lt_succ_of_le ((outside_iff q.num).mp hi).2)
  have hc := card_le_card he
  rw [card_range] at hc
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
    (g:=fun _ => 2*tax R d) fun i hi => ?_).trans ?_)
  · obtain ⟨h₀,h₁⟩ := (outside_iff q.num).mp hi
    exact (ht i h₀ h₁).cost hy
  rw [sum_const,nsmul_eq_mul,toll]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (mul_nonneg (by norm_num) (tax_pos ..).le)

theorem Fine.edge2 (q : Fine R h n d x) (hy : -1 < y) :
    Second (edge R h n) (edgeD R h n) (edgeH R h n) y := by
  have ht (m : ℕ) (hm : m ∈ outside n) := q.regular ((outside_iff q.num).mp hm).1
    ((outside_iff q.num).mp hm).2 hy
  unfold edge edgeD edgeH flank
  exact ⟨HasDerivAt.fun_sum fun m hm => (ht m hm).val,
    HasDerivAt.fun_sum fun m hm => (ht m hm).slope,
    tendsto_finsetSum _ (fun m hm => (ht m hm).cont.tendsto)⟩

theorem Fine.edgeD_le (q : Fine R h n d x) (hy : -1 < y) :
    |edgeD R h n y| ≤ toll R d n :=
  q.cap_sum (fun _ hm hm' => (q.terms hm hm').2.1) hy

theorem Fine.edgeH_le (q : Fine R h n d x) (hy : -1 < y) :
    |edgeH R h n y| ≤ toll R d n :=
  q.cap_sum (fun _ hm hm' => (q.terms hm hm').2.2) hy

end Exciton.Solis
