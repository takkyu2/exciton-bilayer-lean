module

public import Exciton.MicaBase

/-! The observation uses the same trinary law as the density throughout the Gaussian sweep. -/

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

open Bath Function
variable {I T : Type} [Fintype I] [DecidableEq I] [Fintype T] [Nonempty T]
    {R : I → I → ℝ} {d₀ d₁ : I → ℝ} {ρ r₀ : (I → T) → ℝ} {q : (I → T) → E}
    {V : I → T → E} {k : I → T → ℝ}
    {P Q : I → E →ₗ[ℝ] E} {α β γ : ℝ}

variable {Ω Ω' Ω'' : (E →ₗ[ℝ] E) → (E →ₗ[ℝ] E) → Prop}

variable [FiniteDimensional ℝ E]

theorem Passage.record (h : Passage Ω Ω' l L V P Q R α β) (hq : ∀ i, Routes Ω l (1/16) (Q i) 0)
    (hf : Base Ω f g H d) (hd : d + 64*(α*β)^2 ≤ 1/16) (k : I → T → ℝ) :
    ∃ g' H', Base Ω' (layerF L V k (sweep l f)) g' H' (d + 64*(α*β)^2) ∧
    ∀ z, L z = z → ∀ K r, Recorded Ω H d z K r →
      Recorded Ω' H' (d + 64*(α*β)^2) z K
        (elect L (sweep l f) (examine l f r) (Bath.total V) (Bath.total k)) := by
  have h₀ := hf.jet.nn
  have h₁ : d ≤ 1/16 := by linarith only [hd,sq_nonneg (α*β)]
  obtain ⟨g',H',j,hg',hg,hr⟩ := hf.enter h₁ h.frame
  have hm (i : I) (x y : E) : ‖P i (H' x y)‖ ≤ ‖P i y‖ := by
    have ht := hg _ _ ((h.tests i).reduce h₀ h₁) x
    exact (Expense.base ht h₀ y).trans (mul_le_of_le_one_left (norm_nonneg _) (by linarith))
  have hl : Layer P Q L V H' R α β :=
    ⟨h.mirror,h.nn,h.pos,h.rates,h.dist,h.dual,h.small,hm⟩
  have ht := hl.jet j (h.next _ _ h.zero).1 k
  have h₂ : 0 ≤ d+64*(α*β)^2 := by positivity
  have hv (W B) (hw : Ω' W B) (x : E) :
      Graph W B (layerH L V k (sweep l f) g' H' x) 0 (d+64*(α*β)^2) 0 := by
    obtain ⟨h₃,h₄,h₅,h₆⟩ := h.next W B hw
    have he : d+32*(α*β)^2 ≤ d+64*(α*β)^2 := by linarith only [sq_nonneg (α*β)]
    exact (hl.graph j h₃ k h₀ (h₄.reduce (by positivity) (he.trans hd))
      h₅ (hg _ _ (h₆.reduce h₀ h₁)) x).mono (by positivity) he
  refine ⟨_,_,⟨ht.tight h₂ (hv _ _ h.zero),?_,hv⟩,fun z hz K r ht' => ?_⟩
  · exact sway_quiet (J:=jets L H' (Bath.total V))
      (fun i => h.mirror.shift j (Bath.total V i) (Bath.total k i))
      (h.mirror.quiet hg' _)
  obtain ⟨hk,b',hb,hc⟩ := hr z K r ht'
  have ha (i : I) (x : E) : ‖Q i (b' x)‖ ≤ ‖Q i (L z)‖ := by
    rw [hz]
    have hw := Expense.at_test (hc _ _ ((hq i).reduce h₀ h₁) x) h₀ (norm_nonneg _)
    simp only [augment,map_zero,zero_add] at hw
    exact hw.trans (mul_le_of_le_one_left (norm_nonneg _) (by linarith))
  refine ⟨ballot_band _ (fun _ _ => hk _),_,h.mirror.elect j hg' hb _ _,fun W B hw => ?_⟩
  obtain ⟨h₃,h₄,h₅,h₆⟩ := h.next W B hw
  exact hl.aug_graph j hb ha h₃ k h₀ (h₄.reduce h₂ hd) h₅ (hc _ _ (h₆.reduce h₀ h₁))

end Exciton.Glaze
