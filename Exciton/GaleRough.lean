module

public import Exciton.GaleNear

/-! Remove regularity of the perturbation by a uniform approximation on the lifted field. -/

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

variable {z₀ : Row F → Lines N}


theorem Ready.smooth_pair (h : Ready B D R F L) (hd : Fintype.card ι = 3) (hw : regular N)
    (hc : Cold B D R Λ) (hb : broad N) (hs : Suite A Λ a F c (fun i => castLines (z₀ i)))
    (hφ : MildField φ (1/64)) (ht : Tame φ) (hev : ∀ p, φ (-p) = φ p) (y : Point N) :
    combined A Λ (L++F.map Prod.snd) (fun p => gaugeLoss A Λ y p * shell φ p) 0 ≤
      (1+1/900) * centerAt A Λ F (fun i => castLines (z₀ i)) (shell φ) 0 := by
  let d := hs.domain hc hb
  obtain ⟨J,hJ,⟨T⟩⟩ := h.tail
  have h₁ := h.near_pair hd hw hc hb hs hφ ht hev y
  have h₂ := winding_discount d hs T ht.envelope (fun p => (shell_pos ..).le) y
  have h₃ := h.leak hc hb hs d hφ ht hev
  have h₄ : 0 < centerAt A Λ F (fun i => castLines (z₀ i)) (shell φ) 0 := d.central_pos ht _
  rw [leakage] at h₃
  linarith only [h₁,h₂,h₃,h₄]

theorem Ready.rough_pair (h : Ready B D R F L) (hd : Fintype.card ι = 3) (hw : regular N)
    (hc : Cold B D R Λ) (hb : broad N) (hs : Suite A Λ a F c (fun i => castLines (z₀ i)))
    (hφ : Rectangles φ (1/64)) (ht : Tame φ) (hev : ∀ p, φ (-p) = φ p) (y : Point N) :
    combined A Λ (L++F.map Prod.snd) (fun p => gaugeLoss A Λ y p * shell φ p) 0 ≤
      (1+1/900) * centerAt A Λ F (fun i => castLines (z₀ i)) (shell φ) 0 := by
  let d := hs.domain hc hb
  let k : ℝ := 1+1/900
  let z := centerAt A Λ F (fun i => castLines (z₀ i)) (shell φ) 0
  have hl : Tendsto (fun ε => exp ε * (k * (exp ε * z))) (𝓝[>] (0:ℝ)) (𝓝 (k*z)) := by
    simpa using (show Continuous (fun ε => exp ε * (k * (exp ε * z))) by
      fun_prop).continuousWithinAt (x:=0) (s:=Set.Ioi 0) |>.tendsto
  obtain ⟨M,hM⟩ := ht.2
  have hu := hφ.uniform (by norm_num) hM
  refine ge_of_tendsto hl ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨b,hb'⟩ := blur_close hu (show 0 < ε from hε)
  have hm := (hφ.blur ht.1 b).mild (blur_smooth _ ht.1) (by norm_num)
  have hr := h.smooth_pair hd hw hc hb hs hm (ht.blur b) (blur_even b hev) y
  have hq : centerAt A Λ F (fun i => castLines (z₀ i)) (shell (blur b φ)) 0 ≤ exp ε * z :=
    d.central_le (ht.blur b).envelope ht.envelope
      (perturb_le (fun p => by linarith only [(abs_le.mp (hb' p)).1])) 0
  refine (d.full_le (L:=L++F.map Prod.snd) (ht.envelope.gauge A Λ y) ((ht.blur b).envelope.gauge A Λ y)
    (α:=exp ε) ?_ 0).trans ?_
  · intro p
    rw [mul_left_comm (exp ε)]
    exact mul_le_mul_of_nonneg_left (perturb_le (fun p => (abs_le.mp (hb' p)).2) p)
      (zero_le_one.trans (gauge_range ..).1)
  exact mul_le_mul_of_nonneg_left (hr.trans
    (mul_le_mul_of_nonneg_left hq (by norm_num))) (exp_pos _).le

end Exciton.Boreas.Vortex
