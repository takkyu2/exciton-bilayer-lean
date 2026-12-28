module

public import Exciton.MedialOrbit

/-! Finite-box ground ODLRO on the bipartite subdivision with no dependence on the size, pair, or filling in a compact interval. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Medial

open Magnet Spread Cold Weak Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {S : ι → ℕ} [∀ i, NeZero (S i)]
    {p m k : ℕ} {t U ρ ω : ℝ}

theorem medial_order (ht : 0 < t) (hu : 0 < U) (hp : 0 < p)
    (hk : 3 ≤ Fintype.card ι * p)
    (hω : 1/((Fintype.card ι:ℝ)*p+1) < ω) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : ι → ℕ) [∀ i, NeZero (S i)], (∀ i, 3 ≤ S i) →
      ∀ m : ℕ, ω*Fintype.card (Knot S p) ≤ (m:ℝ) →
        (m:ℝ) ≤ (1-ω)*Fintype.card (Knot S p) →
        ∀ x y, c ≤ (groundG (network S p t) m U x y).re := by
  let ρ := ω - 1/((Fintype.card ι:ℝ)*p+1)
  have hρ : 0 < ρ := sub_pos.mpr hω
  refine ⟨_,transported_pos hρ hu ht.le t (Fintype.card ι*p*2) 4,?_⟩
  intro S _ hs m hl hr x y
  have h₀ : 0 < Fintype.card (Point S) := Fintype.card_pos
  have hd : 3*(middle S p)ᶜ.card ≤ (middle S p).card := by
    rw [upper_size,lower_size,mul_comm]
    exact Nat.mul_le_mul_left _ hk
  have hs' : (middle S p)ᶜ.card + 1 < (middle S p).card := by
    have := lower_size S p
    omega
  have he : (ρ*Fintype.card (Knot S p):ℝ) = ω*Fintype.card (Knot S p) - (middle S p)ᶜ.card := by
    rw [lower_size,volume]
    unfold ρ
    push_cast
    have hh : (Fintype.card ι:ℝ)*p+1 ≠ 0 := by positivity
    field_simp
  have hf : ((middle S p).card:ℝ)+ (middle S p)ᶜ.card = Fintype.card (Knot S p) := by
    exact_mod_cast card_add_card_compl (middle S p)
  exact orbit_order (connected_net hp ht hu) (alternating_net t) (degree S p t)
    ht.le (fun _ => (abs_of_pos ht).le) ht (fun _ => le_rfl) hs' hd
    (by linarith) (by linarith) hρ (orbit_cover hs p t) x y

omit [DecidableEq ι] in
theorem choose_parallel [Nonempty ι] (hω : 0 < ω) :
    ∃ p : ℕ, 0 < p ∧ 3 ≤ Fintype.card ι*p ∧ 1/((Fintype.card ι:ℝ)*p+1) < ω := by
  obtain ⟨n,hn⟩ := exists_nat_gt (1/ω)
  have hk := Nat.le_mul_of_pos_left (n+3) (Fintype.card_pos (α:=ι))
  refine ⟨n+3,by omega,by omega,?_⟩
  rw [div_lt_iff₀ (by positivity),mul_comm]
  have ht : (n:ℝ)+3 ≤ (Fintype.card ι:ℝ)*↑(n+3:ℕ) := by exact_mod_cast hk
  nlinarith [(div_lt_iff₀ hω).mp hn]

end Medial

end Exciton
