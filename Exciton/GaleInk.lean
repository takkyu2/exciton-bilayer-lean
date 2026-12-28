module

public import Exciton.GaleFixed

/-! Summation over all integer fields and auxiliary marks for a prescribed displacement. -/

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


theorem Palette.single_bound {U : Type} (d : Palette N U D R) {u v : Raw N → ℝ} {c : ℝ}
    (ht : testable B D R (fun x => c*u x - v x))
    (hu : Summable (d.value u)) (hv : Summable (d.value v)) :
    (∑' a, d.value v a) ≤ c * ∑' a, d.value u a := by
  have he : d.value (fun x => c*u x - v x) = fun a => c*d.value u a - d.value v a := by
    funext a; unfold Palette.value; ring
  have hh := d.all ht (he.symm ▸ (hu.mul_left c).sub hv)
  rw [he,(hu.mul_left c).tsum_sub hv,tsum_mul_left] at hh
  exact sub_nonneg.mp hh

def inserted (A : ι → ℝ) (Λ : ℝ) (y : Point N) (φ : Wind N → ℝ) (p : Wind N) :=
  φ p - log (gaugeLoss A Λ y p)

theorem inserted_cont (hφ : Continuous φ) (A : ι → ℝ) (Λ : ℝ) (y : Point N) :
    Continuous (inserted A Λ y φ) :=
  hφ.sub ((gauge_cont ..).log (fun _ => (zero_lt_one.trans_le (gauge_range ..).1).ne'))

theorem inserted_shell (A : ι → ℝ) (Λ : ℝ) (y : Point N) (φ : Wind N → ℝ) :
    shell (inserted A Λ y φ) = fun p => gaugeLoss A Λ y p * shell φ p := by
  funext p
  rw [shell,shell,inserted,sub_sub_eq_add_sub,add_sub_right_comm,exp_add,
    exp_log (zero_lt_one.trans_le (gauge_range ..).1),mul_comm]

variable {C : Type} [Fintype C] (d : Ink ι C D R)

theorem Ink.marked (hd : Fintype.card ι = 3) (ha : Coeff A) (hc : Cold B D R Λ)
    (hb : broad N) (hw : regular N) (hφ : Extended Φ φ ψ C₀) (y : Point N)
    (hz : Summable (d.term A Λ φ 0)) (hu : Summable (d.term A Λ (inserted A Λ y φ) 0)) :
    d.massAt A Λ (inserted A Λ y φ) 0 ≤ (1+1/800) * d.massAt A Λ φ 0 := by
  let g (f : Wind N → ℝ) := drawIntegrand (d.palette N ha.dim) A Λ f 0
  let e := components N C
  have hs (f : Wind N → ℝ) (h : Summable (d.term A Λ f 0)) : Summable (g f) := by
    apply e.summable_iff.mp
    rwa [show g f ∘ e = _ from d.expansion ha.dim A Λ f 0]
  have ht (f : Wind N → ℝ) : d.massAt A Λ f 0 = ∑' a, g f a := by
    rw [Ink.massAt,← d.expansion ha.dim A Λ f 0]
    exact e.tsum_eq (g f)
  rw [ht,ht]
  refine (d.palette N ha.dim).single_bound (B:=B)
    (u:=orbitTest A Λ (shell φ) 0) (v:=orbitTest A Λ (shell (inserted A Λ y φ)) 0)
    ?_ (hs _ hz) (hs _ hu)
  rw [inserted_shell]
  exact pair_test hd ha hc hb hw hφ y

end Exciton.Boreas.Vortex
