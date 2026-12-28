module

public import Exciton.FloeLeak

/-! The centered winding integral carries almost all of each even branch. -/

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

theorem Ready.leak (h : Ready B D R F L) (hc : Cold B D R Λ) (hb : broad N)
    (hs : Suite A Λ a F c e) (d : GaussianDomain A N Λ)
    (hφ : MildField φ (1/64)) (ht : Tame φ) (hev : ∀ p, φ (-p) = φ p) :
    combined A Λ (L++F.map Prod.snd) (shell φ) 0 ≤
      (1+leakage) * centerAt A Λ F e (shell φ) 0 := by
  obtain ⟨J,hJ,⟨T⟩⟩ := h.tail
  obtain ⟨l,u,g,H,hp,hj,hu,hg⟩ := hs.waves.center (symmetric_shifts ..) hφ le_rfl hev
  obtain ⟨k,hk,he⟩ := central_pool (I:=Row F → Label) hp hs.waves.coef hc.positive hφ le_rfl
  have h₁ (x : Wind N) (hx : Admissible A c (genAt F) x) :
      k * centerAt A Λ F e (shell φ) x = shell u (whole A N x) :=
    (he _ _ _).trans (hu x hx)
  have h₂ := h₁ 0 (admissible_zero A c (genAt F))
  rw [map_zero] at h₂
  refine gap_charge (T.gap h hs.waves.coef hc hb) T.small hs.waves.coef.dim
    (d.apportion hs T ht.envelope (fun _ => (exp_pos _).le) 0)
    (d.central_pos ht _).le (fun z => ?_)
  have hz := T.admissible h hc hs z
  rw [apportioned,add_zero,Function.comp_apply,sub_eq_add_neg,exp_add,mul_left_comm _ (exp _)]
  refine mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left ?_ hk) (exp_pos _).le
  rw [h₁ _ hz,← mul_assoc,h₂]
  exact (hj.envelope le_rfl (hg _ hz)).trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (by linarith only [sq_nonneg ‖whole A N (lattice A Λ (T.field A Λ) z)‖]))
    (exp_pos _).le)

end Exciton.Boreas.Vortex
