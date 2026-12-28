module

public import Exciton.FloeWiring

/-! Read bonds and scaled site sources with control in every spatial weight. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}


open Real Glaze Knots Torus.Trails
variable {G : ℂ → (Point N → ℝ) → ℝ} {c ξ η u v : ℝ} {i₀ j₀ : Point N} {k : ℕ}
    {e f : Edge N} {A : Edge N → ℝ} {Q : ι → Arc} {p : Wind N}

def signal (N : ι → ℕ) (Q : ι → Arc) : Wind N →ₗ[ℝ] (Leads N → ℝ) where
  toFun p i := i.2.elim (10^10 * col p (sourceSlot ι) i.1) (fun a => radianMap N Q p (i.1,a))
  map_add' p q := by
    funext j
    rcases j with ⟨i,_|a⟩
    · exact mul_add _ _ _
    exact congrFun (map_add (radianMap N Q) p q) (i,a)
  map_smul' t p := by
    funext j
    rcases j with ⟨i,_|a⟩
    · exact mul_left_comm _ _ _
    exact congrFun (map_smul (radianMap N Q) t p) (i,a)

omit [DecidableEq ι] [Fintype ι] [∀ i, NeZero (N i)] in
theorem signal_weight (Q : ι → Arc) (w : Point N → ℝ) (p : Wind N) (i : Leads N) :
    signal N Q (weight w p) i = w i.1 * signal N Q p i := by
  rcases i with ⟨x,_|a⟩
  · exact mul_left_comm _ _ _
  exact radian_weight Q w p (x,a)

theorem signal_sq (Q : ι → Arc) (p : Wind N) :
    ∑ e, (signal N Q p e)^2 ≤ 10^21*‖p‖^2 := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_option,sum_add_distrib]
  change (∑ i, (10^10 * col p (sourceSlot ι) i)^2) +
    (∑ i, ∑ a, (radianMap N Q p (i,a))^2) ≤ _
  simp only [mul_pow,← mul_sum]
  have h₁ := radian_sq Q p
  rw [Fintype.sum_prod_type] at h₁
  have h₂ := (sum_le_sum (s:=univ) (fun i _ => col_le p i (sourceSlot ι))).trans_eq (size_sum p)
  linarith only [h₁,h₂,sq_nonneg ‖p‖]

omit [Fintype ι] [∀ i, NeZero (N i)] in
theorem signal_clear (Q : ι → Arc) (hp : cleared p) (x : ℝ) :
    wiring (signal N Q (sourceLine N x+p)) = radianMap N Q p ∧
      buttons (signal N Q (sourceLine N x+p)) = fun _ => x := by
  constructor
  · funext ⟨i,a⟩
    change radianMap N Q (sourceLine N x+p) (i,a) = _
    rw [map_add,Pi.add_apply]
    have he : radianMap N Q (sourceLine N x) (i,a) = 0 := by
      change -(physical (sourceLine N x) i a / _) = 0
      simp [physical,first,other,mainCol,sourceSlot]
    rw [he,zero_add]
  funext i
  change 10^10 * col (sourceLine N x+p) (sourceSlot ι) i = x
  rw [col_add,col_sourceLine,ite_eq_left rfl,hp i,add_zero,mul_div_cancel₀ _ (by norm_num)]

omit [DecidableEq ι] in
theorem signal_bill (hd : Fintype.card ι ≤ 3) :
    65 * (1/10^6:ℝ) + 10^21 * rowBill ι (Option ι) whisper ≤ 1/64 := by
  have h₁ : exp 20 ≤ (3:ℝ)^20 := by
    rw [show (20:ℝ) = (20:ℕ)*1 by norm_num,exp_nat_mul]
    exact pow_le_pow_left₀ (exp_pos _).le (by linarith only [Real.exp_one_lt_d9]) _
  have h₂ : (Fintype.card (Option ι):ℝ) ≤ 4 := by
    exact_mod_cast (show Fintype.card (Option ι) ≤ 4 by rw [Fintype.card_option]; omega)
  unfold rowBill whisper
  refine le_trans ?_ (show 65 * (1/10^6:ℝ) + 10^21 * (1/10^60 * 3^20 * 4 * 15^3) ≤ 1/64 by norm_num)
  gcongr
  norm_num

end Exciton.Boreas.Vortex
