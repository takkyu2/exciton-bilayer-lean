module

public import Exciton.GaleFiber

/-! Control the translation average for a single branch including all windings. -/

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


theorem Ready.near_pair (h : Ready B D R F L) (hd : Fintype.card ι = 3) (hw : regular N)
    (hc : Cold B D R Λ) (hb : broad N) (hs : Suite A Λ a F c (fun i => castLines (z₀ i)))
    (hφ : MildField φ (1/64)) (ht : Tame φ) (hev : ∀ p, φ (-p) = φ p) (y : Point N) :
    centerAt A Λ F (fun i => castLines (z₀ i)) (fun p => gaugeLoss A Λ y p * shell φ p) 0 ≤
      (1+1/1000) * centerAt A Λ F (fun i => castLines (z₀ i)) (shell φ) 0 := by
  let d := hs.domain hc hb
  obtain ⟨k,hk⟩ := prior_done (genAt F)
  obtain ⟨X,Z,π₀,l,hu⟩ := hs.waves.track (fees F) k
  have hn := h.sparse hc hw hs hu.1
  unfold centerAt
  rw [central_gauge d ht.envelope,add_mul,one_mul]
  apply add_le_add le_rfl
  apply average_sites (d.central_pos ht 0).le hn y
  · intro x
    exact d.central_le (ht.envelope.deficit A Λ x (x+y)) ht.envelope
      (fun p => mul_le_mul_of_nonneg_right (deficit_range ..).2 (shell_pos ..).le) 0
  exact fun _ hx hy => clean_pair hd hw hc hs hφ hev hu hk hx hy

theorem winding_discount (d : GaussianDomain A N Λ) (hs : Suite A Λ a F c e) (T : Tail L J)
    (hf : Dominated f) (hn : ∀ p, 0 ≤ f p) (y : Point N) :
    3 * centerAt A Λ F e f 0 - centerAt A Λ F e (fun p => gaugeLoss A Λ y p * f p) 0 ≤
      3 * combined A Λ (L++F.map Prod.snd) f 0 -
        combined A Λ (L++F.map Prod.snd) (fun p => gaugeLoss A Λ y p * f p) 0 := by
  have h₁ := d.apportion hs T hf hn 0
  have hg := hf.gauge A Λ y
  have h₂ := d.apportion hs T hg
    (fun p => mul_nonneg (zero_le_one.trans (gauge_range ..).1) (hn _)) 0
  have hu := (h₁.mul_left 3).sub h₂
  have hh := hu.summable.le_tsum (T.base,0) (fun z _ => by
    simp only [apportioned]
    rw [sub_nonneg,mul_left_comm (3:ℝ)]
    exact mul_le_mul_of_nonneg_left (d.central_le hg hf (fun p =>
      mul_le_mul_of_nonneg_right (gauge_range ..).2 (hn p)) _) (exp_pos _).le)
  rw [hu.tsum_eq] at hh
  simpa only [Pi.sub_apply,apportioned,lattice,T.field_base,winding_zero,zero_add,T.zeroFee,
    exp_zero,one_mul] using hh

end Exciton.Boreas.Vortex
