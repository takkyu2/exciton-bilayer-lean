module

public import Exciton.Dial

/-! The exact canonical tangent for a single bond change at a bounded background. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Embed

open Cold Weak Virtual Magnet Circuit
open scoped ComplexOrder ComplexConjugate MatrixOrder
variable {T ι Z R : Type} [Fintype T] [Fintype ι] [Fintype Z] [Fintype R]
    [DecidableEq T] [DecidableEq ι] [DecidableEq Z] {d : ℕ} {U γ b t β : ℝ}
variable {π : Z → T} {G : Links T ι} {g : Net Z R} {a : T} {i j : ι}
    {α : R → ι} {r : R} {θ : R → ℝ} {S : Mat (Finset Z)} {W : Mat (Fock Z)}

namespace Layout
variable (D : Layout T Z U)
variable {c : T}
variable {s : Finset T}
variable {M N : Mat (Fock Z)} {H H' : Mat D.Config}
variable {δ ϕ : ι → ℝ}
open Defect
variable {m k : ℕ} {ν η : ℝ}
variable {w x : ℝ} {V : ι → Mat (Fock Z)}
variable {K : ℕ}
variable {L p n : ℕ} {y : ℝ}

open Thermal
variable {u v τ : ℝ}
variable {C : ℝ}

variable {l l' : R → ℝ}

structure Budget (G : Links T ι) (α : R → ι) (g : Net Z R) (m p K d : ℕ)
    (γ b β t : ℝ) : Prop where
  route : Routed D.label G g α
  degree : G.Degree d
  cap : 0 ≤ b
  bound : Bound α g b
  gap : D.uniform γ
  size : ∀ a, Fintype.card (D.piece a).X ≤ K
  temp : 0 < β
  small : |t| ≤ weakRadius p K γ (3*b) d
  cold : winter p K γ ≤ β
  inside : D.margin m p

namespace Budget
variable {D}
variable (q : D.Budget G α g m p K d γ b β t)
include q

theorem local_change [Nonempty T] (hl : ∀ e, |l e| ≤ 3) (hl' : ∀ e, |l' e| ≤ 3)
    (hs : ∀ e ≠ r, l' e = l e) :
    let M := D.thermal (bundle α (dial g l) 0) β t
    let N := D.thermal (bundle α (dial g l') 0) β t
    Thermal.mean M (sectionAt Z m m) (N-M) ≤
      spotCost p K d β γ (3*b) t * massOf (sectionAt Z m m) M := by
  intro M N
  let a := D.label (g.dst r)
  let ν := fare p K d β γ (3*b) t + 1
  let C := strength γ (3*b) d
  let f := taxBoth m ν 0
  have hb : 0 ≤ 3*b := mul_nonneg (by norm_num) q.cap
  have hn : 0 ≤ ν := add_nonneg (fare_ge _ _ _ q.temp.le q.gap.1 _ _) zero_le_one
  have hf : BoundedShift f ν := by simpa [f] using taxBoth_shift m hn 0
  have hx : M.IsHermitian := D.thermal_adj (bundle_adj _ _ _) β t
  have hy : N.IsHermitian := D.thermal_adj (bundle_adj _ _ _) β t
  have hw := (count_window q.gap.1 hb q.small q.cold).1
  have he (i) (hi : i ∉ incident G {a}) :
      bundle α (dial g l') 0 i = bundle α (dial g l) 0 i := by
    apply dial_one _ _ _ _ r _ hs
    rintro rfl
    apply hi
    rw [in_incident]
    exact ⟨a,mem_singleton_self _,by rw [q.route r]; exact mem_insert_self ..⟩
  have hh := D.patch_thermal (dial_route q.route l) 0 q.degree hb (bundle_norm (dial_bound q.bound hl') 0)
    (fun _ _ hi => D.hop_free (dial_route q.route l') hi 0) q.gap hw q.temp.le q.size hn hf he
    (hy.add (source_adj Z f)) (by
      rw [symm_self hy]
      exact le_add_of_nonneg_right (smul_nonneg (mul_nonneg q.temp.le (half_pos q.gap.1).le) (D.faultsAt_ge _)))
  rw [card_singleton,pow_one] at hh
  have hp : 0 < factor K ν β γ C t := by unfold factor; positivity
  apply field_tangent hx (D.thermal_keep α (dial g l) 0 β t m) (hy.sub hx)
    (show f m m = 0 by simp [f,taxBoth])
  rw [show M + Thermal.source Z f + (N-M) = N + Thermal.source Z f by abel,
    spotCost,Real.exp_log (mul_pos (by norm_num : (0:ℝ)<9) hp),mul_comm (9:ℝ),mul_assoc]
  exact hh.trans (mul_le_mul_of_nonneg_left
    (D.soft_cap (dial_route q.route l) q.degree hb (dial_bound q.bound hl) q.gap q.size
      q.temp q.small q.cold q.inside) hp.le)

end Budget
end Layout

end Embed

end Exciton
