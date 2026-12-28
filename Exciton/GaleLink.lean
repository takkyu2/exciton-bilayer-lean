module

public import Exciton.GalePair
public import Exciton.VortPhysical
public import Exciton.GaleEval

/-! Integral path functionals read both real gradients and integer translations. -/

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

variable {d : (Edge N → ℝ) →ₗ[ℝ] ℝ} {u : Point N → ℝ}


structure Link (x y : Point N) (d : (Edge N → ℝ) →ₗ[ℝ] ℝ) : Prop where
  real : ∀ u : Point N → ℝ, d (fun e => fd u e.2 e.1) = u x-u y
  int : ∀ z : Lines N, ∃ k : ℤ, d (fun e => (z e.2 e.1:ℝ)) = k

omit [Fintype ι] [∀ i, NeZero (N i)] in
theorem link_walk (hw : Spread.Walk (grid (fun _ => 0)) n x y) : ∃ d, Link x y d := by
  induction hw with
  | stay =>
    exact ⟨0,fun u => by simp,fun z => ⟨0,by simp⟩⟩
  | step he _ ih =>
    obtain ⟨d,hd⟩ := ih
    obtain ⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := he
    · refine ⟨d - LinearMap.proj e,fun u => ?_,fun z => ?_⟩
      · rw [LinearMap.sub_apply,hd.real]
        change _ - (u (tip e)-u e.1) = _
        simp only [grid]
        ring
      obtain ⟨k,hk⟩ := hd.int z
      exact ⟨k-z e.2 e.1,by rw [LinearMap.sub_apply,hk,Int.cast_sub]; rfl⟩
    refine ⟨d + LinearMap.proj e,fun u => ?_,fun z => ?_⟩
    · rw [LinearMap.add_apply,hd.real]
      change _ + (u (tip e)-u e.1) = _
      simp only [grid]
      ring
    obtain ⟨k,hk⟩ := hd.int z
    exact ⟨k+z e.2 e.1,by rw [LinearMap.add_apply,hk,Int.cast_add]; rfl⟩

def chain (x y : Point N) := (link_walk (Spread.shortest (fun _ => 0) x y)).choose

theorem chain_link (x y : Point N) : Link x y (chain x y) :=
  (link_walk (Spread.shortest (fun _ => 0) x y)).choose_spec

def decoder (A : ι → ℝ) (N : ι → ℕ) : Wind N →ₗ[ℝ] (Edge N → ℝ) where
  toFun p e := physicalMap N p e / A e.2
  map_add' p q := by funext e; simp [add_div]
  map_smul' c p := by funext e; simp [mul_div_assoc]

def pairSignal (A : ι → ℝ) (x y : Point N) := (chain x y).comp (decoder A N)

theorem pairSignal_grad (ha : Coeff A) (x y : Point N) (u : Point N → ℝ) :
    pairSignal A x y (grad A u) = u x - u y := by
  have he : decoder A N (grad A u) = fun e => fd u e.2 e.1 := by
    funext e
    change (mainCol (grad A u) e.2 e.1 - 8*other (grad A u) e.1 e.2) / A e.2 = _
    rw [main_grad,other,aux_grad,mul_zero,sub_zero,mul_div_cancel_left₀ _
      (zero_lt_one.trans_le (ha.lo _)).ne']
  rw [pairSignal,LinearMap.comp_apply,he,(chain_link x y).real]

theorem pairSignal_bound (hd : Fintype.card ι = 3) (hw : regular N) (ha : Coeff A)
    (h : Patch A X l₀) (hp : p ∈ l₀) (x y : Point N) : |pairSignal A x y p| ≤ 64 := by
  have hn := h.frame.unit _ hp
  obtain ⟨u,rfl⟩ := patch_potential h hp
  rw [pairSignal_grad ha]
  exact cube_eval hd hw ha hn.le x y

end Exciton.Boreas.Vortex
