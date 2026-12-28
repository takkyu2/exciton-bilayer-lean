module

public import Exciton.ReserveControl

/-! Exponentially small contribution of large connected sets of hopping corrections at any prescribed island. -/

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


variable {ε : ℝ} {c₀ : ℕ} {Ω : Finset ι}

def touches (G : Links T ι) (i j : ι) := j ∈ G.near i
def starts (G : Links T ι) (a : T) (i : ι) := a ∈ G.ends i

omit [Fintype T] in
theorem contact_degree (hd : G.Degree d) (Ω : Finset ι) (a : T) :
    Expansion.Degree (starts G a) (touches G) Ω (2*d) := by
  classical
  apply degree_of_local
  · apply le_trans _ (show d ≤ 2*d by omega)
    refine le_trans (card_le_card ?_) (hd a)
    exact fun i hi => G.in_star.mpr (mem_filter.mp hi).2
  intro i _
  refine le_trans (card_le_card ?_) (G.size hd i)
  exact fun j hj => (mem_filter.mp hj).2

def localPiece (G : Links T ι) (a : T) (Ω : Finset ι) (n : ℕ)
    (f : Finset ι → ℂ) :=
  ∑ I ∈ Ω.powerset, if (reach (starts G a) (touches G) I).card < n then Expansion.mixed f I else 0

omit [Fintype T] in
theorem local_tail (hd : G.Degree d) (hx : 0 ≤ x) {f : Finset ι → ℂ}
    (hf : Control (Expansion.mixed f) Ω (9*x) (2*d)) (a : T) (n : ℕ) :
    ‖f Ω - localPiece G a Ω n f‖ ≤ 81*x/2^n := by
  have he := explore (contact_degree hd Ω a) hf (by positivity) n
  have hr : f Ω = ∑ I ∈ Ω.powerset, Expansion.mixed f I := by
    simpa [subtotal] using (recover f Ω).symm
  rw [hr,localPiece,← sum_sub_distrib]
  rw [show 81*x = 9*(9*x) by ring]
  apply le_trans (le_of_eq ?_) he
  simp only [subtotal,empty_union]
  apply congrArg norm
  refine sum_congr rfl fun I _ => ?_
  rw [cut]
  split <;> split <;> first | omega | simp

namespace Budget
variable {D}
variable (q : D.Budget G α g m p K d γ b β t)
include q

variable [Nonempty T] (hc : D.concord G g α Ω) (hx : β*t^2 ≤ x)
    (ht : |t| ≤ mixingRadius p K d γ b x (Expansion.small (2*d)))
include hc hx ht

theorem single_local (hN : ‖N‖ ≤ 1) (a : T) (n : ℕ) :
    ‖(exp (D.thermal (bundle α g 0) β t) * sectionAt Z m m * N).trace -
      localPiece G a Ω n (D.restored G α g m β t N Ω)‖ ≤ 81*D.packet α g 0 m β t/2^n := by
  have hz : 0 ≤ D.packet α g 0 m β t := mass_ge (section_cut ..) (D.thermal_adj (bundle_adj α g 0) _ _)
  have he := local_tail q.degree hz (q.single_control hc hx ht hN) a n
  have hf : D.restored G α g m β t N Ω Ω =
      (exp (D.thermal (bundle α g 0) β t) * sectionAt Z m m * N).trace := by
    simp [restored,blend_switch]
  rwa [hf] at he

theorem double_local (hk : 0 < k) (hM : ‖M‖ ≤ 1) (hN : ‖N‖ ≤ 1) (a : T) (n : ℕ) :
    let X := D.thermal (bundle α g 0) β t
    ‖twins X X (sectionAt Z m m) M N (dt (k+k)) -
      localPiece G a Ω n (D.doubleRead G α g m β t M N k Ω)‖ ≤ 81*D.packet α g 0 m β t/2^n := by
  have hz : 0 ≤ D.packet α g 0 m β t := mass_ge (section_cut ..) (D.thermal_adj (bundle_adj α g 0) _ _)
  have he := local_tail q.degree hz (q.double_control hc hx ht hk hM hN) a n
  have hf : D.doubleRead G α g m β t M N k Ω Ω =
      twins (D.thermal (bundle α g 0) β t) (D.thermal (bundle α g 0) β t) (sectionAt Z m m)
        M N (dt (k+k)) := by simp [doubleRead,blend_switch]
  rwa [hf] at he

end Budget
end Layout

end Embed

end Exciton
