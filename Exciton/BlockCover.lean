module

public import Exciton.SiteVacuum

/-! A field at the first nonempty position contracts even for an interacting two-mode site. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton.Cold
set_option backward.isDefEq.respectTransparency false

variable {I : Type} [Fintype I] [DecidableEq I]
    {K A B D P F H R : Op I} {n m k : ℕ} {s t u M : ℝ} {x y z : I} {p : Bool}
    {f : Op I →ₗ[ℂ] ℂ} {S : I → Prop}


theorem Light.bound_pair (h : Light K S F) (hD : Cost K 0 D 10) (hm : Deep K f M)
    (he : Ends K f) (hp : Bypass K S k u P) (hb : Word K m t B) :
    ‖f (P*(F*D)*B)‖ ≤ M*2^(k+m)/50 := by
  have hh := h.left hm he hp (hD.mul hb.cost)
  rw [pow_add,← Matrix.mul_assoc,Matrix.mul_assoc (P*F)]
  linarith only [hh]

theorem Light.pair (h : Light K S F) (he : Kᵀ = K) (hd : Dᵀ = F) :
    Drops K S D ∧ Cost K 0 D 10 := by
  constructor
  · rwa [Drops,he,hd]
  have ht := h.2.2.turn
  rwa [he,← hd,transpose_transpose] at ht

theorem word_bound (hm : Deep K f M) (hp : Bypass K S k u P) (hb : Word K m t B) :
    ‖f (P*1*B)‖ ≤ M*2^(k+m) := by
  rw [mul_one]; exact hm.2 _ _ _ (hp.word.mul hb)

theorem line_vacant (h : Light K (· = x) (bit x true)) (hs : Kᵀ = K) :
    Vacua K (· = x) (· = bit x false) (hollow x) := by
  obtain ⟨hd,hc⟩ := h.pair hs (bit_transpose x false)
  refine ⟨fun F hF => ?_,fun F hF y hy p => ?_,?_⟩
  · rw [show F = _ from hF]
    exact hd
  · change F = bit x false at hF
    change y = x at hy
    subst F y
    cases p
    · exact .inl (bit_square ..)
    exact .inr (.inl rfl)
  intro f M hm he k m u t P B hp hb
  rw [hollow_eq,filled,Matrix.mul_sub,Matrix.sub_mul,map_sub]
  apply (norm_sub_le ..).trans
  have hn : 0 ≤ M * 2^(k+m) := mul_nonneg hm.1 (by positivity)
  linarith only [word_bound hm hp hb,h.bound_pair hc hm he hp hb,hn]

theorem line_covered (h : Light K (· = x) (bit x true)) (hs : Kᵀ = K) : Covered K x := by
  intro f M hm he p k m u t P B hp hb
  have ht := hp.mono (T := fun i _ => ¬i = x) (fun _ _ h => h.elim)
  have hn : 0 ≤ M * 2^(k+m) := mul_nonneg hm.1 (by positivity)
  cases p
  · have hh := (line_vacant h hs).bound hm he (F := bit x false) rfl ht hb
    linarith only [hh,hn]
  have hh := h.left hm he ht hb.cost
  rw [pow_add] at hn ⊢
  linarith only [hh,hn]

structure Raised (K : Op I) (x y : I) : Prop where
  fst : Light K (siteSet x y) (singleUp x y)
  snd : Light K (siteSet x y) (singleUp y x)
  both : Light K (siteSet x y) (doubleUp x y)

theorem Raised.vacant (h : Raised K x y) (hx : x ≠ y) (hs : Kᵀ = K) :
    Vacua K (siteSet x y) (siteDown x y) (hollow x * hollow y) := by
  obtain ⟨d₁,c₁⟩ := h.fst.pair hs (single_flip x y)
  obtain ⟨d₂,c₂⟩ := h.snd.pair hs (single_flip y x)
  obtain ⟨d₃,c₃⟩ := h.both.pair hs (double_flip x y)
  refine ⟨?_,fun F hF z hz p => site_hit hx hF hz p,?_⟩
  · rintro _ (rfl|rfl|rfl)
    · exact d₁
    · exact d₂
    exact d₃
  intro f M hm he k m u t P B hp hb
  rw [site_identity hx]
  simp only [Matrix.mul_sub,Matrix.sub_mul,map_sub]
  apply (norm_sub_le ..).trans
  apply (add_le_add_left (norm_sub_le ..) _).trans
  apply (add_le_add_left (add_le_add_left (norm_sub_le ..) _) _).trans
  have hn : 0 ≤ M * 2^(k+m) := mul_nonneg hm.1 (by positivity)
  linarith only [word_bound hm hp hb,h.fst.bound_pair c₁ hm he hp hb,
    h.snd.bound_pair c₂ hm he hp hb,h.both.bound_pair c₃ hm he hp hb,hn]

theorem Raised.covered (h : Raised K x y) (hx : x ≠ y) (hs : Kᵀ = K) : Covered K x := by
  intro f M hm he p k m u t P B hp hb
  have ht := hp.mono (T := fun i _ => ¬siteSet x y i) (fun _ _ h => h.elim)
  have hn : 0 ≤ M * 2^(k+m) := mul_nonneg hm.1 (by positivity)
  cases p
  · rw [down_split x y,Matrix.mul_add,Matrix.add_mul,map_add]
    apply (norm_add_le ..).trans
    have hh := (h.vacant hx hs).bound hm he (F := singleDn x y) (.inl rfl) ht hb
    have hc := (h.both.pair hs (double_flip x y)).2
    linarith only [hh,h.snd.bound_pair hc hm he ht hb,hn]
  rw [up_split x y,Matrix.mul_add,Matrix.add_mul,map_add]
  apply (norm_add_le ..).trans
  have hh := h.fst.left hm he ht hb.cost
  have hc := h.both.bound_pair ((Cost.bit y false).mono (by norm_num)) hm he ht hb
  rw [pow_add] at hn hc ⊢
  linarith only [hh,hc,hn]

end Exciton.Cold
