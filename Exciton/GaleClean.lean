module

public import Exciton.GaleStar
public import Exciton.GalePull
public import Exciton.FloeApportion

/-! At every pair of untouched sites the central integral has a small cosine deficit. -/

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


theorem clean_pair (hd : Fintype.card ι = 3) (hw : regular N) (hc : Cold B D R Λ)
    (hs : Suite A Λ a F c (fun i => castLines (z₀ i)))
    (hφ : MildField φ (1/64)) (hev : ∀ p, φ (-p) = φ p)
    {k₀ : ℕ} {π₀ : Point N → Point N} {Z₁ : Set (Point N × ℕ)}
    (ht : Track A c (genAt F) (shifts A Λ F (fun i => castLines (z₀ i))) (fees F) k₀ X Z₁ π₀ l₀)
    (hk : prior (genAt F) k₀ = univ) (hx : x ∉ X) (hy : y ∉ X) :
    centerAt A Λ F (fun i => castLines (z₀ i)) (fun p => deficit A Λ x y p * shell φ p) 0 ≤
      1/125000 * centerAt A Λ F (fun i => castLines (z₀ i)) (shell φ) 0 := by
  have hi : X ⊆ awayPair x y := by
    intro z hz
    exact mem_erase.mpr ⟨ne_of_mem_of_not_mem hz hy,
      mem_erase.mpr ⟨ne_of_mem_of_not_mem hz hx,mem_univ _⟩⟩
  obtain ⟨l,ψ,G,H,hq,hj,h₁,h₂⟩ := swept_line ht hi hk (symmetric_shifts ..) hφ le_rfl hev
  obtain ⟨b,hh,hm⟩ := pair_complete hq
  let v := Bath.total (shifts A Λ F (fun i => castLines (z₀ i)))
  let r := Bath.total (fees F)
  obtain ⟨d,hd',he⟩ := marked_pool (I:=Row F → Label) hm hs.waves.coef hc.positive hφ le_rfl
  have hu := he v r (fun _ => 1) continuous_const (fun _ => by constructor <;> norm_num)
  simp only [one_mul] at hu
  have hp := he v r _ (deficit_cont A Λ x y) (deficit_range A Λ x y)
  refine le_of_mul_le_mul_left ?_ hd'
  change d * central A Λ v r _ 0 ≤ d * (1/125000 * central A Λ v r _ 0)
  rw [hp,mul_left_comm d,hu,pool_append,pool_append]
  have he' : pool l (addFields v r (fun w => deficit A Λ x y w * shell φ w)) =
      fun p => deficit A Λ x y p * pool l (addFields v r (shell φ)) p :=
    funext (pool_deficit hs.waves.coef hc.positive hq z₀ (shell φ))
  rw [he']
  exact final_star hd hw hs.waves.coef hc hh hm hj h₁ h₂ x y

end Exciton.Boreas.Vortex
