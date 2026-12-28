module

public import Exciton.MicaCredit

/-! Dimension-free variance control throughout an orthogonal Gaussian integral. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Glaze
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W B C L M : E →ₗ[ℝ] E} {A F : E → E} {z x y : E} {d c u v : ℝ}

open MeasureTheory Filter Topology
variable {f : E → ℝ} {g : E → E} {H : E → E →ₗ[ℝ] E} {a w : E}
    {s t K D : ℝ} {p : ℝ → ℝ}

variable {r h : E → ℝ} {b : E → E} {l m : List E}

def examine : List E → (E → ℝ) → (E → ℝ) → E → ℝ
  | [], _, r => r
  | a::l, f, r => examine l (smooth f a) (watch f a r)

variable [FiniteDimensional ℝ E]

theorem Ready.head (h : Ready (a::l) K H) (j : Jet f g H (2*K)) :
    ∃ hm : Mild f g H (2*K) a, Ready l K (response hm) ∧
      Jet (smooth f a) (force f g a) (response hm) (2*K) := by
  obtain ⟨hk,h₁,h₂,h₃⟩ := h
  have hm : Mild f g H (2*K) a := ⟨j,h₁ a List.mem_cons_self⟩
  have hs := h₂.mono hk (show K ≤ 2*K by linarith)
  have h₄ (x : E) : Graph LinearMap.id (0+cov l) (response hm x) 0 K 0 :=
    hm.graph hs.start hs.tail.self (by simpa only [cov,add_assoc] using h₃) x
  exact ⟨hm,⟨hk,fun b hb => h₁ b (List.mem_cons_of_mem _ hb),h₂.tail,h₄⟩,
    hm.output (show 0 ≤ 2*K by positivity) (fun x y => (h₄ x).cost hk h₂.tail.self y)⟩

theorem Ready.credit (h₀ : Ready l K H) (j : Jet f g H (2*K)) (hg : Quiet g)
    (hr : Traced r b) (hh : Quiet h) (hl : Frame l)
    (hb : ∀ y, cov l y = y → ∀ x, 0 ≤ bill H b (fun z => h z + r z*r z) y x) (x : E) :
    0 ≤ examine l f h x + examine l f r x * examine l f r x := by
  induction l generalizing f g H r b h with
  | nil =>
    simpa only [bill,map_zero,norm_zero,zero_pow (by decide : 2 ≠ 0),dot_swap (0:E),
      mul_zero,zero_add,examine] using hb 0 (map_zero _) x
  | cons a l ih =>
    obtain ⟨hm,h₁,h₂⟩ := h₀.head j
    obtain ⟨ha,hc,hu⟩ := hl.cons
    refine ih h₁ h₂ (hm.force_quiet hg) (hm.traced hg hr) (hm.quiet hh) hu ?_
    intro y hy w
    have hyo : dot a y = 0 := by rw [← hy]; exact dot_cov_zero hc _
    rw [← hm.credit hr.val hh]
    refine hm.bill_nonneg hg hr (hh.plus (hr.val.prod hr.val)) ha hyo ?_ w
    intro z u
    refine hb _ ?_ z
    rw [cov,LinearMap.add_apply,map_add,map_smul,cov_zero hc,smul_zero,add_zero,hy,
      ray_apply,map_add,hyo,zero_add,map_smul,dot_self,ha,one_pow,smul_eq_mul,mul_one]

theorem Frame.poincare (hl : Frame l) (j : Jet f g H D) (hd : D ≤ 1/16)
    (hg : Quiet g) (hr : Traced r b) (hh : Quiet h)
    (he : ∀ y, cov l y = y → ∀ x, (dot y (b x))^2 ≤ h x * ‖y‖^2)
    (hn : ∀ x, 0 ≤ h x) (x : E) :
    examine l f (fun z => 2*h z - r z*r z) x + examine l f r x * examine l f r x ≥ 0 := by
  have hx := hl.ready j hd
  have h₁ := ((Quiet.fixed (2:ℝ)).prod hh).minus (hr.val.prod hr.val)
  refine hx.credit (j.enlarge (by linarith [j.nn])) hg hr h₁ hl ?_ x
  intro y hy z
  rw [bill,sub_add_cancel]
  have hu := (dot_abs y (H z y)).trans
    (mul_le_mul_of_nonneg_left (j.bound z y) (norm_nonneg _))
  have hv := he y hy z
  by_cases hq : y = 0
  · subst y
    simp only [map_zero,dot_swap (0:E),norm_zero]
    nlinarith [hn z]
  have hp := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hq)
  have hw : 0 ≤ ‖y‖^2/2 + 2*dot y (b z) + 2*h z := by
    apply nonneg_of_mul_nonneg_right _ hp
    nlinarith only [hv,sq_nonneg (‖y‖^2+2*dot y (b z))]
  nlinarith only [(abs_le.mp hu).1,mul_le_mul_of_nonneg_right hd hp.le,hw,hp]

end Exciton.Glaze
