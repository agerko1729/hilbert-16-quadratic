import AscendDuneCross261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {p : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

open FourCycles (Params)
open Bautin (model)
open Skies.Median (Access)
variable {c : Params} {z : Plane} {b : Bool}
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
variable {v : Shelf.Site}
open FourCycles Confinement
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight Roof)
open Duets (regular_cross)
open FourCycles.Restoration FourCycles.One.Stable
local notation "Δ" => Duets.D
open Fence.Port (Pair)
variable {x y : ℝ}

theorem Glass.pair (h : Glass 2 c m z) : Nonempty (Pair c m) :=
  Fence.Port.pair h.zero h.up h.nest.ge
theorem Backing.high (h : Backing 2 b c m z) (a : Pair c m) (hy : a.hi≤y) (hc : Cross c m y) : y=a.hi := by
  have hs : c.field.trace m≠0 := left_ne_zero_of_mul ((side_mul _).mp h.signed).ne'
  have hh : y∈hits c.field m := ⟨hc.ray,sub_eq_zero.mpr hc.fix⟩
  rw [Duets.exhaust a hs h.toGlass.nest.le,mem_insert_iff,mem_singleton_iff] at hh
  exact hh.resolve_left (a.lt.trans_le hy).ne'

theorem Backing.rises₂ (h : Backing 2 false c m z) : Climbs c m := by
  obtain ⟨a⟩ := h.toGlass.pair
  exact ⟨_,a.right,fun _ hy hh=>(h.high a hy hh).symm ▸ Duets.increasing a h.signed h.toGlass.nest.le h.live⟩
theorem Backing.falls₂ (h : Backing 2 true c m z) : Descends c m := by
  obtain ⟨a⟩ := h.toGlass.pair
  have ht : c.field.trace m<0 := h.signed
  have hw := Duets.exhaust a ht.ne h.toGlass.nest.le
  have eq {x} (hx : Cross c m x) : x=a.lo ∨ x=a.hi := by
    have hv : x∈hits c.field m := ⟨hx.ray,sub_eq_zero.mpr hx.fix⟩
    rwa [hw,mem_insert_iff,mem_singleton_iff] at hv
  obtain ⟨x,hx,hc,hd⟩ := sink_up a.left ht
  rw [(eq hc).resolve_right (hx.trans_lt a.lt).ne] at hd
  have hu := hd.lt_of_ne (regular_cross h.live a.left).symm
  obtain ⟨y,hy,hg⟩ := Duets.downward a
  have he := (eq hy).resolve_left fun e=>hu.not_ge (e ▸ hg)
  have hf := hg.lt_of_ne (regular_cross h.live hy)
  rw [he] at hf
  exact ⟨_,a.right,fun _ hr hc=>(h.high a hr hc).symm ▸ hf⟩
open Bautin.Sky (res)
variable {d : Params}
structure Warmer (c d : Params) : Prop where
  q : c.q=d.q
  C : c.C=d.C
  A : c.A=d.A
  gain : ∀{y:ℝ},0<y → c.e*y+c.j<d.e*y+d.j

namespace Warmer
variable (h : Warmer c d)
include h
theorem run (m y : ℝ) : Flight.run c m y=Flight.run d m y := by
  simp [Flight.run,Bautin.Sky.dip,Bautin.Sky.off,Bautin.Sky.g,h.A,h.q]
theorem press (m : ℝ) (hy : 0<y) : res c m y<res d m y := by
  unfold res Bautin.Sky.dip Bautin.Sky.off Bautin.Sky.g Params.k
  rw [h.A,h.q,h.C]
  linarith only [h.gain hy]
def roof (w : LargerSide c) (u : Flight d) : Roof c := by
  refine ⟨w,d,h.q,h.C,u,u.tangent,u.ratioTerm,u.tangent_rate,u.tangent_bound,u.ratio_bound,
    u.end_high,u.ratioTerm_high,?_⟩
  intro y hy
  have hz : u.ratioTerm y*Flight.run d (u.tangent y) y=res d (u.tangent y) y := div_mul_cancel₀ _ (u.run_pos hy).ne'
  rw [h.run,hz]
  exact h.press _ hy
def fence (w : LargerSide d) (u : Flight c) : Bautin.Sky.Fence d := by
  refine ⟨w,c,h.q.symm,h.C.symm,u,u.tangent,u.ratioTerm,u.tangent_rate,u.tangent_bound,u.ratio_bound,
    u.end_high,u.ratioTerm_high,?_⟩
  intro y hy
  have hz : u.ratioTerm y*Flight.run c (u.tangent y) y=res c (u.tangent y) y := div_mul_cancel₀ _ (u.run_pos hy).ne'
  rw [←h.run,hz]
  exact h.press _ hy
theorem sharp (w : Well c m) (u : Flight d) : 0<w.roof (h.roof w.region u) := by
  apply (w.roof_at _ 0).mp
  rw [show launch m 0=m by simp [launch]]
  refine ⟨w.upper,?_⟩
  rw [Roof.span_run,←evalu,w.zero,Prod.snd_zero,sub_zero,h.run]
  exact u.run_pos w.upper
end Warmer

theorem Glass.up_clear (h : Glass n c m z) (ht : c.θ<0) (hg : Climbs c m)
    (hh : Warmer c d) : ¬Nonempty (Flight d) := by
  rintro ⟨v⟩
  let w := h.toSun.well ht h.pure h.up h.zero
  exact no_roof w h.pure hg (hh.roof w.region v) (hh.sharp w v)
theorem Glass.down_clear (h : Glass n c m z) (ht : c.θ<0) (hg : Descends c m)
    (hh : Warmer d c) : ¬Nonempty (Flight d) := by
  rintro ⟨v⟩
  let w := h.toSun.well ht h.pure h.up h.zero
  exact w.no_fence h.pure hg ⟨hh.fence w.region v⟩
theorem Backing.back_clear (h : Backing n b c m z) (ht : c.θ<0)
    (hh : Warmer c.flipped d.flipped) : ¬Nonempty (Flight d.flipped) :=
  fun ⟨v⟩ => h.no_back_roof ht ⟨hh.roof (h.toSun.large ht).mirror v⟩

end Chambers.Ascend.Dune
