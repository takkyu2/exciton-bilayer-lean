module

public import Exciton.FloeApportion

/-! An explicit loss estimate outside the distinguished residual label and winding. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}


open Glaze MeasureTheory Filter Topology Real
variable {A : ι → ℝ} {Λ D R α β γ ε : ℝ} {φ ψ f g : Wind N → ℝ}
    {p w : Wind N} {l₀ : List (Wind N)} {B : ℕ}

variable {F : List (ℕ × Packet N)} {L : List (Packet N)}
    {a : ι} {c : Row F → Point N} {e : Row F → Edges N} {J : Type} [Fintype J]

theorem GaussianDomain.center_le (d : GaussianDomain A N Λ) (hs : Suite A Λ a F c e)
    (T : Tail L J) (hf : Dominated f) (hn : ∀ p, 0 ≤ f p) (p : Wind N) :
    centerAt A Λ F e f p ≤ combined A Λ (L++F.map Prod.snd) f p := by
  have hu := d.apportion hs T hf hn p
  have hh := hu.summable.le_tsum (T.base,0)
    (fun _ _ => mul_nonneg (exp_pos _).le (sum_nonneg fun _ _ =>
      mul_nonneg (exp_pos _).le (anchored_nn hn _)))
  rw [hu.tsum_eq,apportioned,lattice,T.field_base,winding_zero,zero_add,zero_add,T.zeroFee,
    exp_zero,one_mul] at hh
  exact hh

def leakage : ℝ := 1/10000000

theorem leakage_pos : 0 < leakage := by norm_num [leakage]

theorem gap_charge {b : J → ℝ} {o : J} {θ : J → ι → ℝ} {r : J × (ι → ℤ) → Wind N}
    {m M : ℝ} {f : J × (ι → ℤ) → ℝ} (h : Gap o r b θ)
    (hi : Fintype.card J ≤ 3) (hj : Fintype.card ι ≤ 3) (hs : HasSum f m)
    (hp : 0 ≤ M) (he : ∀ z, f z ≤ M * exp (b z.1 - ‖r z‖^2/8)) :
    m ≤ (1+leakage)*M := by
  classical
  obtain ⟨c,hc⟩ := h.far
  let v := fun z : J × (ι → ℤ) => exp (-32) * Glaze.decay (z.2 - c z.1)
  have hv (z) : 0 ≤ v z := by unfold v Glaze.decay; positivity
  obtain ⟨a,ha,hu⟩ := has_decay c (exp_pos (-32)).le hv (fun _ => le_rfl)
  have ht := hasSum_ite_eq (o,(0 : ι → ℤ)) M
  have hh : m ≤ M + M * a := by
    refine hasSum_le (fun z => (he z).trans ?_) hs (ht.add (ha.mul_left M))
    by_cases hz : z = (o,0)
    · subst z
      simp only [h.zero,h.init,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_div,
        sub_zero,exp_zero,mul_one,ite_true]
      exact le_add_of_nonneg_right (mul_nonneg hp (hv _))
    simp only [hz,ite_false,zero_add]
    refine mul_le_mul_of_nonneg_left ?_ hp
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (exp_decay _) (exp_pos (-32)).le)
    rw [← exp_add,exp_le_exp]
    linarith only [hc.2 z hz]
  have h₁ : (Fintype.card J:ℝ) ≤ 3 := by exact_mod_cast hi
  have h₂ : (4:ℝ)^Fintype.card ι ≤ 4^3 := pow_le_pow_right₀ (by norm_num) hj
  have hb : a ≤ leakage := hu.trans <| (mul_le_mul exp_32
    (mul_le_mul h₁ h₂ (by positivity) (by norm_num)) (by positivity) (by positivity)).trans
    (by norm_num [leakage])
  linarith only [hh,mul_le_mul_of_nonneg_left hb hp]

end Exciton.Boreas.Vortex
