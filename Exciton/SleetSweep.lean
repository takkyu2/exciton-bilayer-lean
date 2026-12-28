module

public import Exciton.FrostGraph

/-! Lossless propagation through a finite ordered list of Gaussian directions. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Glaze
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W B C L M : E →ₗ[ℝ] E} {A F : E → E} {z x y : E} {d c u v : ℝ}

open MeasureTheory Filter Topology
variable {f : E → ℝ} {g : E → E} {H : E → E →ₗ[ℝ] E} {a w : E}
    {s t K D : ℝ} {p : ℝ → ℝ}

variable {l m : List E}

def sweep : List E → (E → ℝ) → E → ℝ
  | [], f => f
  | a::l, f => sweep l (smooth f a)

def cov : List E → E →ₗ[ℝ] E
  | [] => 0
  | a::l => cov l + ray a

def Safe (W B : E →ₗ[ℝ] E) (l : List E) (d : ℝ) :=
  ∀ u v, l = u ++ v → Fits W (B+cov v) d

theorem Safe.self (h : Safe W B l d) : Fits W (B+cov l) d := h [] l rfl

theorem Safe.tail (h : Safe W B (a::l) d) : Safe W B l d :=
  fun u v he => h (a::u) v (by rw [he]; rfl)

theorem Safe.start (h : Safe W B (a::l) d) : Fits W (B+cov l+ray a) d := by
  rw [add_assoc]
  exact h.self

theorem Safe.mono (h : Safe W B l d) (hu : 0 ≤ u) (hd : u ≤ d) : Safe W B l u :=
  fun x y he => (h x y he).reduce hu hd

theorem cov_append (l m : List E) : cov (l++m) = cov m+cov l := by
  induction l with
  | nil => simp [cov]
  | cons a l ih => simp only [List.cons_append,cov,ih,add_assoc]

theorem sweep_append (l m : List E) (f : E → ℝ) : sweep (l++m) f = sweep m (sweep l f) := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih => exact ih _

theorem Graph.cost (h : Graph W B A 0 d 0) (hd : 0 ≤ d)
    (hb : Fits W B (2*d)) : ∀ y, ‖W (A y)‖ ≤ 2*d*‖W y‖ := by
  intro y
  have hm : ‖W (A y)‖ ≤ d*‖W (y+B (A y))‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow]
    simpa only [sub_zero,zero_pow (by decide : 2 ≠ 0),add_zero] using h y
  rw [map_add] at hm
  have hh := hm.trans (mul_le_mul_of_nonneg_left (norm_add_le _ _) hd)
  have hk := (fits_iff (by positivity)).mp hb (A y)
  linarith only [hh,hk]

theorem Graph.beginning (h : ∀ y, ‖W (A y)‖ ≤ d*‖W y‖)
    (hd : 0 ≤ d) (hb : Fits W B (2*d)) : Graph W B A 0 (2*d) 0 := by
  intro y
  rw [sub_zero,zero_pow (by decide : 2 ≠ 0),add_zero,← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  have ht : ‖W y‖ ≤ ‖W (y+B (A y))‖ + ‖W (B (A y))‖ := by
    refine (le_of_eq ?_).trans (norm_sub_le ..)
    rw [← map_sub,add_sub_cancel_right]
  have hk := (fits_iff (by positivity)).mp hb (A y)
  linarith only [h y,hk,mul_le_mul_of_nonneg_left ht hd]

def Ready (l : List E) (K : ℝ) (H : E → E →ₗ[ℝ] E) :=
  0 ≤ K ∧ (∀ a ∈ l, 2*K*‖a‖^2 ≤ 1/4) ∧ Safe LinearMap.id 0 l (2*K) ∧
  ∀ x, Graph LinearMap.id (0+cov l) (H x) 0 K 0

def Carries (l : List E) (H J : E → E →ₗ[ℝ] E) :=
  ∀ (W B : E →ₗ[ℝ] E) (d c : ℝ) (z : E), Safe W B l d →
    (∀ x, Graph W (B+cov l) (H x) z d c) → ∀ x, Graph W B (J x) z d c

variable [FiniteDimensional ℝ E]

theorem Ready.run (h : Ready l K H) (j : Jet f g H (2*K)) :
    ∃ g' H', Jet (sweep l f) g' H' (2*K) ∧ Carries l H H' := by
  induction l generalizing f g H with
  | nil =>
    refine ⟨g,H,j,fun W B d c z _ h => ?_⟩
    simpa only [cov,add_zero] using h
  | cons a l ih =>
    obtain ⟨hk,h₁,h₂,h₃⟩ := h
    have hm : Mild f g H (2*K) a := ⟨j,h₁ a List.mem_cons_self⟩
    have hs := h₂.mono hk (show K ≤ 2*K by linarith)
    have h₄ (x : E) : Graph LinearMap.id (0+cov l) (response hm x) 0 K 0 :=
      hm.graph hs.start hs.tail.self (by simpa only [cov,add_assoc] using h₃) x
    have jr := hm.output (show 0 ≤ 2*K by positivity)
      (fun x y => (h₄ x).cost hk h₂.tail.self y)
    have hr : Ready l K (response hm) :=
      ⟨hk,fun b hb => h₁ b (List.mem_cons_of_mem _ hb),h₂.tail,h₄⟩
    obtain ⟨g',H',j',hc⟩ := ih hr jr
    refine ⟨g',H',j',fun W B d c z hw hg => hc W B d c z hw.tail ?_⟩
    exact hm.graph hw.start hw.tail.self (by simpa only [cov,add_assoc] using hg)

end Exciton.Glaze
