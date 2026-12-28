module

public import Exciton.GaleRough
public import Exciton.FloeTotal

/-! Pass the insertion through source minimization and through every positive packet mixture. -/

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


variable {Φ : ℝ → Wind N → ℝ} {C₀ : ℝ → ℝ} {M : List (Packet N)}


theorem Ready.fixed_pair (h : Ready B D R F L) (hd : Fintype.card ι = 3) (hw : regular N)
    (hc : Cold B D R Λ) (hb : broad N) (hs : Suite A Λ a F c (fun i => castLines (z₀ i)))
    (hφ : Extended Φ φ ψ C₀) (y : Point N) :
    combined A Λ (L++F.map Prod.snd) (fun p => gaugeLoss A Λ y p * shell φ p) 0 ≤
      (1+1/800) * combined A Λ (L++F.map Prod.snd) (shell φ) 0 := by
  let d := hs.domain hc hb
  obtain ⟨x,hx,h₁⟩ := hφ.toBand.common d (hφ.stable d hc.positive hs)
  obtain ⟨J,hJ,⟨T⟩⟩ := h.tail
  have h₂ := d.center_le hs T hφ.least.envelope (fun _ => (shell_pos ..).le) 0
  have h₃ := h.rough_pair hd hw hc hb hs (hφ.localize x hx) (hφ.window _ hx) (hφ.even _ hx) y
  have h₄ := d.full_le (L:=L++F.map Prod.snd) (hφ.least.envelope.gauge A Λ y)
    ((hφ.window _ hx).envelope.gauge A Λ y) (α:=1) (fun p => by
      rw [mul_left_comm (1:ℝ)]
      exact mul_le_mul_of_nonneg_left (hφ.toBand.below hx _) (zero_le_one.trans (gauge_range ..).1)) 0
  rw [one_mul] at h₄
  have h₅ : 0 < centerAt A Λ F (fun i => castLines (z₀ i)) (shell φ) 0 := d.central_pos hφ.least _
  rw [leakage] at h₁
  unfold centerAt at h₂ h₃ h₅
  linarith only [h₁,h₂,h₃,h₄,h₅]

theorem final_pair (hd : Fintype.card ι = 3) (ha : Coeff A) (hc : Cold B D R Λ)
    (hb : broad N) (hw : regular N) (h : Final B (lastStage N) D R M)
    (hφ : Extended Φ φ ψ C₀) (y : Point N) :
    combined A Λ M (fun p => gaugeLoss A Λ y p * shell φ p) 0 ≤
      (1+1/800) * combined A Λ M (shell φ) 0 := by
  have hd' : 2 ≤ Fintype.card ι := by omega
  obtain ⟨F,L,hr,hf⟩ := to_ready hd' ha hc hw h
  obtain ⟨i,_,_⟩ := axes hd'
  obtain ⟨c,z,hs⟩ := hr.steel hd ha hc hw i
  have hh (f : Wind N → ℝ) : combined A Λ M f 0 = combined A Λ (L++F.map Prod.snd) f 0 :=
    hf _ (orbit_restricted A Λ f 0)
  rw [hh,hh (shell φ)]
  exact hr.fixed_pair hd hw hc hb hs hφ y

theorem pair_test (hd : Fintype.card ι = 3) (ha : Coeff A) (hc : Cold B D R Λ)
    (hb : broad N) (hw : regular N) (hφ : Extended Φ φ ψ C₀) (y : Point N) :
    testable B D R (fun x => (1+1/800)*orbitTest A Λ (shell φ) 0 x -
      orbitTest A Λ (fun p => gaugeLoss A Λ y p * shell φ p) 0 x) := by
  intro L hg hl
  apply (decompose ha.dim hc.start (last_covers N) hg hl).nonneg
  intro M hm
  rw [readout_slope,sub_nonneg]
  exact final_pair hd ha hc hb hw hm hφ y

end Exciton.Boreas.Vortex
