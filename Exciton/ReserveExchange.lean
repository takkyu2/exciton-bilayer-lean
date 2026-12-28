module

public import Exciton.ReserveDisc
public import Exciton.MarginCost

/-! A uniform mixed-difference bound relative to any partially exchanged system. -/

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

open Ribbon
variable {J F I B : Finset ι} {g' : Net Z R}

open Expansion Cascade
variable {ρ : ℝ} {Y : Finset ι}

namespace Budget
variable {D}
variable (q : D.Budget G α g m p K d γ b β t)
include q

variable {ε : ℝ} {g₁ g₂ : Net Z R} {θ₁ θ₂ : R → ℝ}

theorem reserve_exchange [Nonempty T] (hy : D.concord G g α Y)
    (hε : 0 < ε) (hx : β*t^2 ≤ x)
    (ht : |t| ≤ mixingRadius p K d γ b x ε)
    (hyf : Disjoint Y F) (hr₁ : Routed D.label G g₁ α) (hw₁ : Bound α g₁ b)
    (he₁ : ∀ i ∉ F, bundle α g₁ θ₁ i = bundle α g 0 i)
    (hr₂ : Routed D.label G g₂ α) (hw₂ : Bound α g₂ b)
    (he₂ : ∀ i ∉ F, bundle α g₂ θ₂ i = bundle α g 0 i)
    (hk : 0 < k) (hM : ‖M‖ ≤ 1) (hN : ‖N‖ ≤ 1) :
    ‖Expansion.mixed (fun I =>
        twins (D.blend G (bundle α g₁ θ₁) (Y ∪ (F \ I)) β t)
          (D.blend G (bundle α g₂ θ₂) (Y ∪ (F \ I)) β t)
          (sectionAt Z m m) M N (dt (k+k))) F‖ ≤
      ε^F.card * 9 * massOf (sectionAt Z m m) (D.blend G (bundle α g 0) Y β t) := by
  obtain ⟨J,hj,hp,hc⟩ := G.cover.packing (G.size q.degree) F
  let A := extraFactor p K d γ b x ε
  have hA : 0 < A := extraFactor_pos _ _ _ _ _ _ hε
  let ρ := 2 / roll p K d γ b x A ^ ((2*d)^2)
  have hu := roll_pos p K d γ b x hA
  have hv := pow_le_one₀ hu.le (show roll p K d γ b x A ≤ 1 from min_le_left ..)
    (n:= (2*d)^2)
  have hρ : 1 < ρ := by
    unfold ρ
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have ht' := (le_div_iff₀' (zero_lt_one.trans hρ)).mp ht
  have hz : 0 ≤ massOf (sectionAt Z m m) (D.blend G (bundle α g 0) Y β t) :=
    mass_ge (section_cut ..) (q.blend_control 0 Y).adj
  refine le_trans ?_ (margin_cost p K d q.gap.1 q.cap hx hε hc hz)
  refine mixed_restrict hj (fun A => twins (D.blend G (bundle α g₁ θ₁) (Y ∪ A) β t)
    (D.blend G (bundle α g₂ θ₂) (Y ∪ A) β t) (sectionAt Z m m) M N (dt (k+k))) ?_
  intro B hb hd
  have hb' (i) (hi : i ∉ F) : i ∈ Y ∪ B ↔ i ∈ Y := by
    have hi' : i ∉ B := fun h => hi (hb h)
    simp [hi']
  have hd' : Disjoint (Y ∪ B) J := disjoint_union_left.mpr ⟨hyf.mono_right hj,hd⟩
  simp only [← union_assoc]
  exact disc_trace rfl hk (section_cut ..) hM hN hρ
    (q.reserve_disc hy hr₁ hw₁ he₁ hp hd' hj hb' hρ.le ht')
    (q.reserve_disc hy hr₂ hw₂ he₂ hp hd' hj hb' hρ.le ht')

theorem reserve_equal [Nonempty T] (hy : D.concord G g α Y)
    (hε : 0 < ε) (hx : β*t^2 ≤ x)
    (ht : |t| ≤ mixingRadius p K d γ b x ε) (hN : ‖N‖ ≤ 1)
    (hyf : Disjoint Y F) :
    ‖Expansion.mixed (fun I =>
      (exp (D.blend G (bundle α g 0) (Y ∪ (F \ I)) β t) * sectionAt Z m m * N).trace) F‖ ≤
      ε^F.card * 9 * massOf (sectionAt Z m m) (D.blend G (bundle α g 0) Y β t) := by
  have he := q.reserve_exchange (θ₁:=0) (θ₂:=0) (F:=F) hy hε hx ht hyf
    q.route q.bound (fun _ _ => rfl) q.route q.bound (fun _ _ => rfl)
    (k:=1) one_pos (M:=1) (by simp) hN
  simpa only [twin_equal (D.blend_keep G (keep_bundle m α g 0) _ β t)] using he

end Budget
end Layout

end Embed

end Exciton
