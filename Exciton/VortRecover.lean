module

public import Exciton.VortFee
public import Exciton.CragLoss

/-! Recover a real primitive of the integer curl after all gradient integrations. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}


variable {B : ℕ} {D R : ℝ} {P Q S : Packet N}

variable {F G : List (ℕ × Packet N)} {L M : List (Packet N)} {W : List (Packet N) → Prop}

variable {A : ι → ℝ} {Λ : ℝ} {b : ι → Point N → ℝ} {q : Faces N}
    {u : Point N → ι → ℝ} {p w : Wind N}

def lift (A : ι → ℝ) (Λ : ℝ) (b : ι → Point N → ℝ) (u : Point N → ι → ℝ) : Wind N :=
  pack fun x => Sum.elim (fun i => A i*Λ*b i x + u x i)
    (Sum.elim (fun i => u x i / 8) (fun _ => 0))

def first (p : Wind N) (x : Point N) (i : ι) := mainCol p i x

def other (p : Wind N) (x : Point N) (i : ι) := col p (.inr (.inl i)) x

def physical (p : Wind N) (x : Point N) (i : ι) := first p x i - 8*other p x i

def recover (A : ι → ℝ) (Λ : ℝ) (p : Wind N) (i : ι) (x : Point N) :=
  physical p x i / (A i*Λ)

section
omit [DecidableEq ι] [Fintype ι] [∀ i, NeZero (N i)]

theorem physical_lift (A : ι → ℝ) (Λ : ℝ) (b : ι → Point N → ℝ) (u : Point N → ι → ℝ)
    (x : Point N) (i : ι) : physical (lift A Λ b u) x i = A i*Λ*b i x := by
  change A i*Λ*b i x + u x i - 8*(u x i / 8) = _
  ring

theorem physical_sub (p w : Wind N) (x : Point N) (i : ι) :
    physical (p-w) x i = physical p x i - physical w x i := by
  simp only [physical,first,other,mainCol,col_sub]; ring

theorem lift_neg (A : ι → ℝ) (Λ : ℝ) (b : ι → Point N → ℝ) (u : Point N → ι → ℝ) :
    lift A Λ (-b) (-u) = -lift A Λ b u := by
  apply wind_ext
  rintro (i|i|i) x <;> simp [col,lift,pack,neg_div,add_comm]

end

omit [DecidableEq ι] [∀ i, NeZero (N i)] in
theorem recover_lift (h : Coeff A) (hΛ : 0 < Λ) (b : ι → Point N → ℝ) (u : Point N → ι → ℝ) :
    recover A Λ (lift A Λ b u) = b := by
  funext i x
  have hi := zero_lt_one.trans_le (h.lo i)
  rw [recover,physical_lift,mul_comm (A i*Λ),mul_div_cancel_right₀ _ (by positivity)]

omit [∀ i, NeZero (N i)] in
theorem recover_closed (h : Coeff A) (hΛ : 0 < Λ) (hp : ClosedAt A p x) (i j : ι) :
    rcurl (recover A Λ p) x i j = 0 := by
  have hi := zero_lt_one.trans_le (h.lo i)
  have hj := zero_lt_one.trans_le (h.lo j)
  have ha : other p (x+Torus.unit N i) j = other p x j := sub_eq_zero.mp (hp.2 (.inl j) i)
  have hb : other p (x+Torus.unit N j) i = other p x i := sub_eq_zero.mp (hp.2 (.inl i) j)
  have he := hp.1 i j
  simp only [rcurl,fd,recover,physical,first,ha,hb]
  simp only [fd] at he
  field_simp
  linarith only [he]

theorem recover_whole (h : Coeff A) (hΛ : 0 < Λ) (p : Wind N)
    (x : Point N) (i j : ι) :
    rcurl (recover A Λ (whole A N p)) x i j = rcurl (recover A Λ p) x i j := by
  have he := recover_closed h hΛ (whole_sub A p univ x (mem_univ _)) i j
  simp only [rcurl,fd,recover,physical_sub,sub_div] at he ⊢
  linarith only [he]

theorem realizes.whole_lift (he : realizes b q univ) (h : Coeff A) (hΛ : 0 < Λ)
    (u : Point N → ι → ℝ) : realizes (recover A Λ (whole A N (lift A Λ b u))) q univ := by
  intro x hx i j
  rw [recover_whole h hΛ,recover_lift h hΛ,he x hx]

end Exciton.Boreas.Vortex
