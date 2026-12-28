module

public import Exciton.FloeShare

/-! Transfer a twist estimate to the distinguished label before eliminating the common source. -/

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

theorem Suite.domain (hs : Suite A Λ a F c e) (hc : Cold B D R Λ) (hb : broad N) :
    GaussianDomain A N Λ := by
  obtain ⟨_,_,_,hp,_⟩ := hs.waves.complete (fees F)
  exact gaussian_domain hp hs.waves.coef hc.toColdEnough hb

theorem Ready.dip (h : Ready B D R F L) (hc : Cold B D R Λ) (hb : broad N)
    (hs : Suite A Λ a F c e) (hφ : Rectangles φ (1/64)) (ht : Tame φ)
    (hev : ∀ p, φ (-p) = φ p)
    (hp : Admissible A c (genAt F) p) (hn : ‖whole A N p‖ ≤ 1/4) :
    combined A Λ (L++F.map Prod.snd) (shell φ) p + combined A Λ (L++F.map Prod.snd) (shell φ) (-p) ≤
      ((2-‖whole A N p‖^2/8)*(1+leakage)) * centerAt A Λ F e (shell φ) 0 := by
  let d := hs.domain hc hb
  let j := 2-‖whole A N p‖^2/8
  let k := j*(1+leakage)
  let z := centerAt A Λ F e (shell φ) 0
  have hj : 0 ≤ j := by unfold j; nlinarith [norm_nonneg (whole A N p)]
  have hk : 0 ≤ k := mul_nonneg hj (by norm_num [leakage])
  have hl : Tendsto (fun ε => exp ε * (k * (exp ε * z))) (𝓝[>] (0:ℝ)) (𝓝 (k*z)) := by
    simpa using (show Continuous (fun ε => exp ε * (k * (exp ε * z))) by
      fun_prop).continuousWithinAt (x:=0) (s:=Set.Ioi 0) |>.tendsto
  obtain ⟨M,hM⟩ := ht.2
  have hu := hφ.uniform (by norm_num) hM
  refine ge_of_tendsto hl ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨b,hb'⟩ := blur_close hu (show 0 < ε from hε)
  have hm := (hφ.blur ht.1 b).mild (blur_smooth _ ht.1) (by norm_num)
  have hr := h.fall hc hb hs hm le_rfl (blur_even b hev) hp hn
  have hv := h.leak hc hb hs d hm (ht.blur b) (blur_even b hev)
  have hw := d.full_le (L:=L++F.map Prod.snd) ht.envelope (ht.blur b).envelope
    (perturb_le (fun p => (abs_le.mp (hb' p)).2))
  have hq : centerAt A Λ F e (shell (blur b φ)) 0 ≤ exp ε * z :=
    d.central_le (ht.blur b).envelope ht.envelope
      (perturb_le (fun p => by linarith only [(abs_le.mp (hb' p)).1])) 0
  refine (add_le_add (hw p) (hw (-p))).trans ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  refine (hr.trans (mul_le_mul_of_nonneg_left hv hj)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left hq hk

end Exciton.Boreas.Vortex
